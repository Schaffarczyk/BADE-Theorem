# BADE – the edge of the Betz actuator disc, formalised in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24775307.svg)](https://doi.org/10.5281/zenodo.24775307)

A Lean 4 / Mathlib formalisation of what can currently be proved about the
inviscid flow past an actuator disc with the Betz-optimal load, with emphasis on
the flow at the disc edge.

**The main statement (the "BADE conjecture") is not proved.** This repository
contains the proved parts, a precise formal statement of the conjecture, and one
theorem that reduces the conjecture to an explicit list of named hypotheses.

Lean 4.35.0, Mathlib v4.35.0. The library `BADE` contains no `sorry`; all 294
checked results depend only on the standard axioms `propext`,
`Classical.choice`, `Quot.sound` (`Axioms.lean`).

## What is to be shown

Steady, incompressible, inviscid, axisymmetric flow without swirl past an
actuator disc of unit radius in a uniform stream (speed 1, density 1). The disc
carries the constant pressure drop Δp = 4/9 (thrust coefficient 8/9, the Betz
optimum). The flow is irrotational except on a vortex sheet that leaves the disc
edge and separates the slipstream from the outer flow.

**BADE conjecture.** There is a solution of the Euler equations of this kind
such that

1. the strength of the vortex sheet is bounded along the whole sheet;
2. near the edge the sheet is asymptotically a Schmidt–Sparenberg logarithmic
   spiral (θ ± ln ρ tends to a constant in polar coordinates about the edge);
3. velocity and sheet strength are bounded in a neighbourhood of the edge;
4. far downstream the sheet tends to a cylinder of finite radius.

The formal statement is `BADE_conjecture` in `BADE/Statement.lean` (with
`sorry`; this file is not part of the library). The objects are defined in
`BADE/FlowDefs.lean`.

## What has been achieved

| Part | Content | State | Files |
|---|---|---|---|
| T0 | Bernoulli from Euler; head 1/2 upstream, drop 4/9 across the disc | proved | `Bernoulli`, `Topology` |
| T1 | Jump \|v⁺\|² − \|v⁻\|² = 8/9 on the sheet | proved up to two hypotheses on the position of the sheet | `Topology` |
| T2 | 4/(9M) ≤ γ ≤ 2M for the sheet strength | proved, given a speed bound M | `FlowParts`, `Bernoulli` |
| T3 | The Schmidt–Sparenberg spiral is an exact solution of the local edge problem | proved | `SchmidtSparenberg`, `PowerLawUniqueness` |
| T4 | Its velocity is bounded and has no limit at the edge | proved | `FlowParts` |
| T5 | No one-sided limits of the velocity at the edge; no cone with the full jump | proved; the statement about minimisers is conditional | `EdgeC1`, `Theorem4`, `ConeReduction`, `EdgeBlowUp`, `ACFFunctional`, `BlowUpExistence` |
| T6 | The edge of the global flow is in the spiral state (item 2) | local results only: rigidity of the spiral among logarithmic spirals, no neutral modes, the planar edge problem is the limit problem of the global flow, blow-up limits of the global stream function exist, are harmonic off the limit sheet and, given item 2, vanish on a logarithmic spiral; the jump 8/9 holds at every scale and passes to the limit if the one-sided gradients converge | `SelfSimilar`, `StripLemmas`, `SpiralRigidity`, `NeutralModes`, `EdgeScaling`, `GlobalBlowUp`, `BlowUpEquation`, `BlowUpSpiral`, `BlowUpJump`, `Weyl` |
| T7 | Balances of the stream tube | mass and energy derived; axial momentum assumed | `Balances`, `StreamTube` |
| T8 | Far wake: u_w = 1/3, u_d = 2/3, r_w = √2 | proved from the balances | `MomentumTheory`, `StreamTube`, `Conditional` |
| BadeCp | Power coefficient for uniform load b: c_P = 4 b ψ_e; the sheet enters only through ψ_e | proved, given a stream function | `PowerCoefficient` |
| Adiabatic | Adiabatic law of the slowly turning spiral: dB/d ln ρ = −2B³, M = ½ coth(2πB) | first-order formula derived from the Plemelj representation; the law proved as limits B → 0 of it; for the sheet itself a conjecture | `Adiabatic`, `AdiabaticPlemelj`, `AdiabaticODE`, `EdgeAttraction`, `AdiabaticStatement` |
| T9 | Existence of the global flow | open | `FlowDefs`, `Statement` |

`BADE_conditional` (`BADE/Conditional.lean`) collects T0–T2, T7 and T8 in one
theorem about a given flow: under the hypotheses listed in the structure
`BADEHypotheses`, the jump is 8/9, the sheet strength is bounded from both
sides, and items 1, 3 and 4 hold with the sharp values r_w = √2, u_w = 1/3,
u_d = 2/3. `BADE_reduction` shows that the conjecture follows from the existence
of a flow satisfying these hypotheses together with item 2.

### Additional theorem `BadeCp` (v0.2.0)

For a disc with uniform pressure drop `b` the power coefficient is

    c_P = 4 b ψ_e ,

where ψ_e is the value of the Stokes stream function on the vortex sheet, i.e. the
flux through the disc divided by 2π (`BadeCp` in `BADE/PowerCoefficient.lean`). The
shape and position of the sheet enter c_P only through this one number: any two flows
with the same ψ_e have the same c_P, whatever their sheets look like. For b = 4/9 and
mean disc velocity 2ψ_e = 2/3 this gives c_P = 16/27 (`BadeCp_betz`).

What the theorem does not say: ψ_e itself is determined by the whole flow, and the
power is *defined* as the integral of Δp · u over the disc, taken as the limit of the
sections x → 0⁻; it is not derived from an energy balance. Hypotheses: a stream
function exists and the sections close to the disc are regular
(`DiscSectionsRegular`).

### Additional result `BADE.adiabatic` (v0.3.0)

Outside the edge state the sheet is a spiral whose turning rate B (radians per
e-fold of the distance ρ from the edge) varies slowly. The adiabatic law is

    dB/d ln ρ = −2 B³ [1 + O(B²)],      M = ½ coth(2πB) [1 + O(B²)],

with V_out² = λ²(M + ½), V_in² = λ²(M − ½), λ² = −2b.

Proved (`BADE/Adiabatic.lean`, no `sorry`):

* `adiabatic_first_order`, `adiabatic_first_order_M`: for the first-order formula
  (bracket h + B′K with h(κ) = 1/(1 − e^{−2πκ}), κ = 2B/(1 − iB); tangency is
  Im(h + B′K) = 0 and M + ½ = Re(h + B′K)), B′/B³ → −2 and M / (½ coth 2πB) → 1 as
  B → 0⁺. `hasDerivAt_adH`, `hasDerivAt_adH'`: the h′, h″ used are the derivatives of h.
* `adiabatic_integral`, `adiabatic_solution`: B′ = −2B³ gives 1/B² = 4 ln(ρ/ρ_s).
* `coth_law_product`: M = ½ coth(2πB) is the relation V_out V_in sinh(2πB) = −b.
* `tanhRate_leading`: the closed form B′ = −(B²/π) tanh(2πB) has the leading term −2B³.

Conjectures (`BADE/AdiabaticStatement.lean`, with `sorry`, not part of the library):

* `adiabatic_inner_conjecture`: for a solution of the plane inner problem whose turning
  rate tends to zero far from the edge, (dB/d ln ρ)/B³ → −2.
* `adiabatic_betz_conjecture`: the Betz flow exists and there are 0 < c₁ < c₂ such that
  for c₁ < ρ < c₂ its sheet is a spiral about the edge with B > 0 and
  |B′/B³ + 2| ≤ 12 B². The constant 12 is the correction c ≈ 11.5 of the first-order
  formula, rounded up; the expected range is about 10⁻¹² < ρ < 10⁻².

Derived (`BADE/AdiabaticPlemelj.lean`, no `sorry`): the first-order formula itself, from
the Plemelj representation q̄² = λ²/(2πi) ∫ conj(dt)/(t − ζ). The sheet near a point ζ₀
is expanded as θ_s(ξ₀ + u) = θ_s − Bu − ½B′u², i.e. t(u) = ζ₀ exp(au − iB′u²/2),
a = 1 − iB.

* `plemelj_integrand_eq`: e^{2iϑ_s} conj(t′(u))/(t(u) − ζ₀) is the integrand
  P(u) = (a/ā) e^{āu + iB′u²/2}(ā + iB′u)/(e^{φ(u)} − 1) used below.
* `plemelj_hasDerivAt`: its derivative with respect to B′ at B′ = 0 (the part linear in B′).
* The path is rotated to v = au and placed on the line Im v = −π, where the integrals
  converge absolutely; this fixes the constant of the Plemelj formula.
  `plemeljBase_eq`: the base integral is h(κ), via the Beta integral
  ∫ e^{sx}/(1 + e^x) dx = Γ(s)Γ(1 − s) = π/sin(πs), s = 1 + iκ
  (`integral_exp_div_one_add_exp`). `plemeljFirst_eq`: the integral of the B′-part is K;
  its moments are the s-derivatives of the base integral (differentiation under the
  integral sign) and one term is removed by integration by parts. Both for 0 < B < 1.
* `adiabatic_from_plemelj`, `adiabatic_from_plemelj_M`: the rate and M given by tangency
  of these integrals satisfy B′/B³ → −2 and M / (½ coth 2πB) → 1.

Not proved: that the terms neglected in the first-order formula (B′², B″, the sheet far
from ζ₀) are small (a multiple-scale expansion without an error bound); that rotating the
path is the right regularisation for the actual sheet; the correction constant c.

## Addendum: blow-up limits of the global stream function (`BADE/GlobalBlowUp.lean`)

First step of the global part of T6: compactness of the rescalings at the edge, on the
level of the stream function. Extra named hypothesis `SheetMeetsLinesCountably`: the
sheet meets every line x = const and every line r = const in a countable set (true for a
logarithmic spiral).

Proved (no `sorry`):

* `psi_lipschitz_box`: if the speed is at most M near the edge, the stream function is
  Lipschitz there, |ψ(q) − ψ(p)| ≤ (1 + d) M (|Δx| + |Δr|) on the square of half side d
  about the edge. The velocity may jump across the sheet and the disc.
* `psi_edge`: ψ = ψ_e at the edge.
* `global_blowUp_exists`, `BADEHypotheses.blowUp_exists`: for every sequence ρₙ → 0⁺
  there are a subsequence and a Lipschitz function Ψ₀ on the plane, Ψ₀(0) = 0, such that
  (ψ(E + ρX) − ψ_e)/ρ → Ψ₀(X) along it at every point X.

Not proved: that Ψ₀ is harmonic off a limit sheet, that it satisfies the jump condition
|∇Ψ₀⁺|² − |∇Ψ₀⁻|² = 8/9, that its zero set is a logarithmic spiral, and that Ψ₀ does not
depend on the subsequence.

## Addendum: the equation of a blow-up limit (`BADE/BlowUpEquation.lean`)

Second step of the global part of T6. In the fluid region the Stokes stream function
satisfies Δψ = ψ_r / r = u (Stokes operator plus irrotationality), so the rescaled
functions satisfy ΔΨₙ = ρₙ u(E + ρₙX) → 0.

Proved (no `sorry`):

* `rescPsi_weak_identity`: ∫ Ψₙ Δφ = ρₙ ∫ u(E + ρₙX) φ(X) dX for C² test functions φ
  supported where E + ρₙX lies in the fluid region (integration by parts along coordinate
  lines, `line_parts`, `weak_parts_x`, `weak_parts_r`).
* `blowUp_limit_weakHarmonic`, `blowUp_exists_weakHarmonic`: a blow-up limit Ψ₀ satisfies
  ∫ Ψ₀ Δφ = 0 for every C² test function φ with compact support in an open set U that
  the rescaled sheets and disc eventually avoid. Ψ₀ is weakly harmonic off the limit
  sheet.

Weyl's lemma (weakly harmonic and continuous implies harmonic) is proved in
`BADE/Weyl.lean`, see below. Not proved: the jump condition 8/9 for Ψ₀ across the limit sheet; that the limit
sheet is a logarithmic spiral; independence of the subsequence.

## Addendum: the zero set of a blow-up limit (`BADE/BlowUpSpiral.lean`)

Third step of the global part of T6. Item 2 (`SchmidtSparenbergEdge`) is a hypothesis here.

Proved (no `sorry`):

* `blowUp_zero_of_approx`: Ψ₀ = 0 at every point approximated by points of the rescaled
  sheets.
* `blowUp_zero_on_spiral`, `exists_phase_subseq`, `blowUp_spiral_exists`: if the sheet is a
  Schmidt–Sparenberg spiral at the edge, then along a subsequence of any ρₙ → 0⁺ the
  blow-up limit Ψ₀ exists, is weakly harmonic on open sets avoided by the rescaled sheets
  and disc, and vanishes on the logarithmic spiral r ↦ r (cos(α₀ − σ ln r), sin(α₀ − σ ln r)),
  σ = ±1.

This links item 2 to the planar limit problem; it does not prove item 2. Not proved: the
jump condition 8/9 for Ψ₀ across the spiral, that Ψ₀ vanishes only on the spiral, and
weak harmonicity on the whole complement of the spiral.

## Addendum: the jump 8/9 at the limit spiral (`BADE/BlowUpJump.lean`, `BADE/JumpStatement.lean`)

Fourth step of the global part of T6.

Proved (no `sorry`):

* `psiGradSq_rescPsi`: the rescaling (ψ(E + ρX) − ψ_e)/ρ keeps gradients.
* `rescaled_sheet_jump`: at every scale ρ and every rescaled sheet point the one-sided
  limits of |∇Ψ_ρ|² along the normal exist and differ by (8/9) r².
* `blowUp_jump_of_convergence`: if rescaled sheet points converge and the one-sided values
  of |∇Ψₙ|² there converge to G⁺, G⁻, then G⁺ − G⁻ = 8/9.

Conjecture (`BADE/JumpStatement.lean`, with `sorry`, not part of the library):

* `blowUp_jump_conjecture`: along a subsequence the blow-up limit Ψ₀ vanishes on a
  logarithmic spiral and the one-sided limits of |∇Ψ₀|² across it differ by 8/9.

The convergence of the one-sided gradients is the missing ingredient. It would follow from
non-degeneracy of ψ at the sheet and C¹ convergence up to the sheet from both sides, the
hard step of free boundary regularity.

## Addendum: reduction theorem (`BADE/Reduction.lean`, summary in [`REDUCTION.md`](REDUCTION.md))

Proved (no `sorry`): `BADE_of_open_statements`. The conjecture follows from four open
statements written out as `Prop`s: L1 existence of a flow with the core properties
(`BetzCore`), L2 bounded speed on the sheet and near the edge for every such flow, L3 the
axial momentum balance for every such flow, L4 the spiral state at the edge (BADE 2) for
every such flow with L2. `REDUCTION.md` states the problem, the four statements, what is
proved towards L4, the relation to recent work on non-minimising Bernoulli free
boundaries (Kriventsov–Weiss 2025), and four questions for free boundary experts.

## Addendum: Weyl's lemma and harmonic blow-up limits (`BADE/Weyl.lean`)

Mathlib v4.35.0 has no Weyl lemma; it is proved here for the plane, by mollification and
the Poisson formula.

Proved (no `sorry`):

* `weyl_lemma`: if U is an open subset of the plane, f is continuous on the plane and
  ∫ f Δφ = 0 for every C² test function φ with compact support in U, then f is harmonic on
  U (Mathlib's `HarmonicOnNhd`, read on ℂ).
* `weyl_lemma_analyticAt`: under the same hypotheses f is real-analytic on U.
* `poisson_of_weak`: such an f is given by its Poisson integral on every closed disc in U.
* `blowUp_limit_harmonic`, `blowUp_exists_harmonic`: a continuous blow-up limit Ψ₀ is
  harmonic, not only weakly harmonic, on every open set U that the rescaled sheets and
  disc eventually avoid; such limits exist along a subsequence of every ρₙ → 0⁺.

Not proved: any statement about Ψ₀ at the limit sheet itself (jump condition 8/9), the
shape of the limit sheet, and which open sets are avoided (this is a hypothesis on U).
Continuity of f is assumed on the whole plane, which is enough for Ψ₀.

## Addendum: the speed bound L2 – product bound and pressure bound (`BADE/SpeedBound.lean`)

The open statement L2 asks for a bound M of the speed on the sheet and near the edge
(`SpeedBound F M δ`). It is reduced here to weaker or equivalent inputs. "Position of the
sheet" stands for the two hypotheses `outer_side` and `wake_side` of `BADEHypotheses`.

Proved (no `sorry`):

* `IsBetzFlow.sheet_speed_of_product`: for a Betz flow with the position of the sheet, if
  |v⁺| |v⁻| ≤ P on the whole sheet, then |v⁺| and |v⁻| are at most √(P + 8/9) there. The
  reason is the jump |v⁺|² − |v⁻|² = 8/9 (`speeds_le_of_product`: |v⁻| ≤ √P).
  `product_le_of_sheet_speed`: conversely a speed bound M gives the product bound M².
* `IsBetzFlow.sheet_speed_of_pressure`: |v⁺|² = 1 − 2p and |v⁻|² = 1/9 − 2p on the sheet, so
  p ≥ p_min on the sheet gives |v⁺| ≤ √(1 − 2p_min) and |v⁻| ≤ √(1/9 − 2p_min).
  `IsBetzFlow.speed_of_pressure`: the bound √(1 − 2p_min) at every fluid point that is
  connected to upstream infinity or lies behind the disc.
* `IsBetzFlow.speedBound_of_pressure`: p ≥ p_min on the sheet and in the fluid within
  distance δ of the edge gives `SpeedBound F (√(1 − 2p_min)) δ`, if every fluid point there
  is of one of the two kinds.
* `IsBetzFlow.pressure_ge_of_speed`, `IsBetzFlow.pSheet_ge_of_speed`: conversely |v| ≤ M
  gives p ≥ 1/18 − M²/2.
* `IsBetzFlow.exists_speedBound_iff_pressure`: under the same hypotheses a speed bound
  exists if and only if the pressure is bounded below on the sheet and near the edge
  ("no infinite suction").

Not proved: the product bound itself, i.e. a monotonicity formula of
Alt–Caffarelli–Friedman type for the two phases (ψ − ψ_e)^± up to the edge; a lower bound
for the pressure; that every fluid point near the edge is connected to upstream infinity
or lies behind the disc (a hypothesis here). The product bound concerns the sheet only, not
the fluid near the edge. L2 remains open.

## Addendum: mean speed, sheet strength under co-directionality, and the edge on an annulus (`BADE/TransitTime.lean`)

Consequences of the jump |v⁺|² − |v⁻|² = 8/9 on the sheet that need no speed bound M, and a
finite-range form L4E of the edge statement BADE 2. "Position of the sheet" again stands for
`outer_side` and `wake_side`.

**Restriction (v0.9.1).** The bound γ ≤ 2√2/3 below rests on the hypothesis
`CoDirectionalOnSheet` (wake-side velocity a non-negative multiple of the outer one). That
hypothesis is expected to hold only outside the stagnation point of the wake-side flow on the
sheet and to fail in the edge state: in the Schmidt–Sparenberg spiral the wake-side velocity
on the sheet is −e^(−π) times the outer one, and numerical evidence (manuscript in
preparation) shows one wake-side stagnation point on the sheet, with the one-sided velocities
co-directional on one side of it and opposed on the other. So
`boundedStrength_of_coDirectional` does not apply to the conjectured flow near the edge, and
item (1) is not obtained from it. Where the velocities are opposed, γ > 2√2/3; see the
addendum on `CounterFlow.lean` below.

Proved (no `sorry`):

* `betz_jump_algebra`: for a, b ≥ 0 with a² − b² = 8/9: (a + b)/2 ≥ √2/3,
  (a − b)(a + b)/2 = 4/9 and a − b ≤ 2√2/3 (general J > 0: `sqrt_le_of_sq_sub_sq`,
  `mean_ge_of_sq_sub_sq`, `sub_mul_mean_of_sq_sub_sq`, `sub_le_sqrt_of_sq_sub_sq`).
* `Flow.meanSpeed_ge_of_jump`, `IsBetzFlow.meanSpeed_ge`: the mean speed
  (|v⁺| + |v⁻|)/2 on the sheet is at least √2/3 – it never stagnates. No speed bound.
* `CoDirectionalOnSheet F` (a hypothesis, not proved for any flow): at every sheet point
  v⁻ = c v⁺ with c ≥ 0. `IsBetzFlow` only makes both velocities tangent to the sheet.
  Under it, `Flow.gamma_of_jump_coDirectional`: γ = |v⁺| − |v⁻|, γ · mean = 4/9,
  γ ≤ 2√2/3.
* `IsBetzFlow.boundedStrength_of_coDirectional`: a Betz flow with the position of the sheet
  and co-directional one-sided velocities on the whole sheet satisfies BADE 1
  (`BoundedStrength`) with the constant 2√2/3, without a speed bound. The lower bound
  γ ≥ 4/(9M) still needs M. (Not applicable near the edge, see the restriction above.)
* `IsBetzFlow.integral_gamma_eq`, `IsBetzFlow.integral_gamma_le`: for 0 < a ≤ b in the sheet
  parameter, ∫ₐᵇ γ ds = (4/9) ∫ₐᵇ ds/mean and ∫ₐᵇ γ ds ≤ (2√2/3)(b − a). The sheet
  parameter s is not required to be arclength (`FlowDefs.lean`); only if it is, this reads
  "vortex mass = 4/9 × transit time". That reading is a remark, not a theorem.
* `L4E F ρ₀ δ ε`, `SpiralEdgeOnAnnulus`: the spiral law |θ + σ ln ρ − c| ≤ ε at every sheet
  point with ρ₀ ≤ ρ ≤ δ – what a numerical computation, which never reaches ρ = 0, can test.
  `spiralEdge_param_of_schmidtSparenberg`: BADE 2 gives the law with error ε for parameters
  0 < s < η (the limit in BADE 2 is in s, not in ρ). With the hypothesis `EdgeOnlyAtStart`
  (the sheet comes near the edge only at s → 0; `IsBetzFlow.edgeOnlyAtStart` derives it from
  `IsBetzFlow` if no sheet point with s > 0 is the edge point),
  `spiralEdge_annulus_of_schmidtSparenberg` and `L4E_of_schmidtSparenberg`: BADE 2 implies,
  for every ε > 0, L4E on every annulus ρ₀ ≤ ρ ≤ δ for some δ > 0.
  `SpiralEdgeOnAnnulus.winding`: two sheet points in the annulus satisfy
  |(θ₁ − θ₂) + σ (ln ρ₁ − ln ρ₂)| ≤ 2ε (winding count).

Not proved: L4E for the real flow (it is a consequence of the open statement L4, not a
replacement for it in the reduction theorem); co-directionality (expected to be false near
the edge); finite length of the sheet
near the edge. L4E gives no bound on the arclength in the annulus: closeness of the angle to
the spiral law is a C⁰ statement and does not control the length of the curve. L1–L4 are
unchanged. The BADE conjecture remains unproved.

## Addendum: the axial momentum balance L3 reduced to two weaker hypotheses (`BADE/MomentumBalance.lean`)

L3 (`OpenFroude`: 4/9 = 2ψ_e (1 − u_w)) is not proved. It is replaced by two separately
named hypotheses (`Prop` definitions, not axioms). Control volume per radian: the cylinder
[x₁, x₂] × [0, R] with x₁ < 0 < x₂, R > 1 (it contains the disc).

* `CylinderMomentumBalance F` (L3a): for every such cylinder the net axial momentum flux
  through the boundary, ∫₀ᴿ r(u² + p)(x₂, r) dr − ∫₀ᴿ r(u² + p)(x₁, r) dr + ∫ R u v(x, R) dx,
  equals the disc force −(4/9)·(1/2) = −2/9. It stands in for the divergence theorem across
  the sheet up to the edge and excludes a force concentrated at the edge. It does not
  mention ψ_e, u_w, r_w.
* `FarFieldDecay F uw rw` (L3b): along one sequence of such cylinders with x₁ → −∞,
  x₂ → +∞, R → ∞ (all limits taken together, no order imposed) the end-face fluxes of
  momentum and mass approach those of the idealised far field (upstream u = 1, p = 0;
  downstream u = u_w for r < r_w, u = 1 outside, p = 0), and on the mantle |u − 1| ≤ η with
  η · ∫|R v| dx → 0. It does not mention 4/9. The mantle mass flux is derived from the stream
  function (`IsStreamFunction.cylinder_mass_balance`), the mantle momentum flux from it and
  u → 1 (`mantle_mom_sub_mass_le`); ψ_e = u_w r_w²/2 is `psi_e_far_wake` (`BetzCore.psi_e_eq`).

Proved (no `sorry`): `froude_of_momentum_balance` (L3a ∧ L3b with the stream function and
ψ_e = u_w r_w²/2 give 4/9 = 2ψ_e (1 − u_w)); `OpenMomentumBalance`, `OpenFarFieldDecay` and
`openFroude_of_open` (they imply `OpenFroude`); `BADE_of_open_statements'`,
`BADE_conjecture_of_open_statements'` (the reduction theorem with L3 replaced by L3a, L3b;
the old theorem is unchanged); `farField_consistent` (the far-field values add up to −2/9 at
u_w = 1/3, r_w = √2 – a check of the numbers only).

Not proved: L3a from `IsBetzFlow` (divergence theorem on a domain cut by the sheet up to the
edge; no edge force, tied to L2); L3b (asymptotics of the outer flow, source-like decay, and
the far wake on the end face); that either hypothesis holds for an actual flow. The BADE
conjecture remains unproved.

## Addendum: co- and counter-directional velocities on the sheet (`BADE/CounterFlow.lean`)

A correction to the `TransitTime` addendum. Both orientations of the one-sided velocities are
treated; nothing assumes co-direction. "Position of the sheet" stands for `outer_side` and
`wake_side`; v⁻ = c v⁺ with a real coefficient c, and "jump" means |v⁺|² − |v⁻|² = 8/9 at the
point.

Proved (no `sorry`):

* `sum_mul_half_sub_of_betz_jump`, `sum_ge_of_betz_jump`, `sum_eq_iff_of_betz_jump`: for
  a, b ≥ 0 with a² − b² = 8/9: (a + b)(a − b)/2 = 4/9, a + b ≥ 2√2/3, and a + b = 2√2/3 iff
  b = 0.
* `IsBetzFlow.collinearOnSheet`: a Betz flow with the position of the sheet satisfies
  `CollinearOnSheet` (v⁻ = c v⁺ at every sheet point, c of either sign). Both one-sided
  velocities are orthogonal to the normal, the normal is non-zero (`sheet_regular`) and
  v⁺ ≠ 0 by the jump. No extra hypothesis.
* At a point with v⁻ = c v⁺ and the jump: c² < 1 (`Flow.coeff_sq_lt_one`), γ = (1 − c)|v⁺|
  (`Flow.gamma_eq_coeff`), γ²(1 + c) = (8/9)(1 − c) (`Flow.gamma_sq_coeff`). With the signed
  mean `Flow.signedMean` (the component of (v⁺ + v⁻)/2 along v⁺, equal to (1 + c)|v⁺|/2),
  γ · signedMean = 4/9 for either sign of c (`Flow.gamma_mul_signedMean`).
* `Flow.gamma_le_iff_coeff_nonneg`, `Flow.gamma_ge_iff_coeff_nonpos`,
  `Flow.gamma_gt_iff_coeff_neg`: γ ≤ 2√2/3 iff c ≥ 0, γ ≥ 2√2/3 iff c ≤ 0, γ > 2√2/3 iff
  c < 0. `Flow.gamma_eq_iff_stagnation`: γ = 2√2/3 iff c = 0 iff v⁻ = 0 – the value 2√2/3
  is taken exactly at a stagnation point of the wake-side flow on the sheet.
* `IsBetzFlow.sheet_trichotomy`: at every sheet point of a Betz flow with the position of
  the sheet, either v⁻ = 0 and γ = 2√2/3, or c > 0 and γ < 2√2/3, or c < 0 and γ > 2√2/3.
* `CounterDirectionalAt F s` (v⁻ = c v⁺ with c < 0);
  `Flow.not_coDirectional_of_counterDirectionalAt`,
  `IsBetzFlow.not_coDirectional_of_counterDirectionalAt`: counter-direction at one sheet
  point with the jump refutes `CoDirectionalOnSheet F` and gives γ > 2√2/3 there.
* Schmidt–Sparenberg model: `ss_wake_eq_neg_exp_mul`, `ss_counterDirectional` (on the sheet
  the wake-side conjugate velocity is −e^(−π) times the outer one, counter-direction at every
  point); `ss_sheet_strength_betz` (with V = `ssSpeed (8/9)` the sheet strength is
  V(1 + e^(−π)) and strictly larger than 2√2/3); `ss_sheet_strength_sq`
  (γ² = (8/9)(1 + e^(−π))/(1 − e^(−π))); `ss_strength_mul_signedMean` (γ times the signed mean
  (1 − e^(−π))V/2 equals 4/9).

Not proved: that a global flow satisfying L4 (`SchmidtSparenbergEdge`) is counter-directional
near the edge – L4 concerns only the geometry of the sheet, and the link to the velocities on
the sheet is not proved; the existence or position of a wake-side stagnation point on the
sheet for any flow; a bound on γ in the counter-directional part, so item (1) of the
conjecture is not obtained. The BADE conjecture remains unproved.

A map of all results and their dependencies (green: theorem, red: conjecture, grey:
hypothesis) is in [`DEPENDENCIES.md`](DEPENDENCIES.md).

## Addendum: the perturbed adiabatic ODE (`BADE/AdiabaticODE.lean`)

For the actual sheet the adiabatic law can at best hold up to an error. This file
proves what a *perturbed* law implies for the turning rate B as a function of
ξ = ln ρ (no `sorry`):

* `adiabatic_rate_of_limit`: if B > 0 and B′/B³ → −2 as ξ → ∞, then 4ξB² → 1,
  i.e. B ~ (4 ln ρ)^{−1/2}; `adiabatic_sq_tendsto_zero`: B² → 0 (not assumed);
  `adiabatic_rate_in_rho`: the same in the variable ρ.
* `inner_rate_of_adiabatic_limit`: the conclusion of `adiabatic_inner_conjecture`
  implies 4ξB² → 1 for the turning rate B = −Θ′ of the inner problem.
* `adiabatic_log_correction`: if B → 0 and |B′/B³ + 2| ≤ cB² eventually, then
  |1/B² − 4ξ| ≤ K + c ln ξ: the error O(B²) changes 1/B² only by a logarithm.
* `adiabatic_range_bound`: on a finite range [ξ₁, ξ₂] (the form of
  `AdiabaticOnRange`), |B′/B³ + 2| ≤ cB² and cB² ≤ β give
  |1/B(ξ₂)² − 1/B(ξ₁)² − 4(ξ₂ − ξ₁)| ≤ 2β(ξ₂ − ξ₁).
* `tendsto_div_of_tendsto_hasDerivAt`: f′ → L implies f(x)/x → L.

Context: in the "Potential Theoretic Reduction to ODE" of Li, Lin, Weiss and Xie
(arXiv:2608.18913) a representation formula evaluated on the free surface yields a
perturbed integral equation for the profile, and the last steps pass from the
perturbed equation to the ODE and its asymptotics. This file is the analogue of those
last steps for the adiabatic law, in the simplest form (first-order ODE, perturbation
already in differential form). Not proved: the perturbed law itself for the sheet,
i.e. the derivation from the Biot–Savart / Plemelj representation with an error bound;
`adiabatic_inner_conjecture` and `adiabatic_betz_conjecture` remain conjectures.

## Addendum: the edge state as a backward attractor (`BADE/EdgeAttraction.lean`)

With the sheet written as θ = Θ(ξ), ξ = ln ρ, and turning rate B = −Θ′, the
Schmidt–Sparenberg spiral is B ≡ 1. Proved (no `sorry`):

* `adRate_one`, `adM_one`, `one_half_lt_adM_one`: B = 1 is a fixed point of the
  first-order formula (κ = 1 + i, e^{−2πκ} = e^{−2π} is real, so Im h = 0), and there
  M = 1/(1 − e^{−2π}) − ½ > ½. (Im h also vanishes at B = 1/√3 and B = √3, where
  M < ½; not formalised.)
* `backward_exp_attraction`: (B − B*)B′ ≥ μ(B − B*)² on (−∞, ξ₀] gives
  |B(ξ) − B*| ≤ |B(ξ₀) − B*| e^{μ(ξ − ξ₀)}: a fixed point that repels outwards
  attracts exponentially towards the edge.
* `tendsto_atBot_of_hasDerivAt_exp_bound`: |g′| ≤ C e^{μξ} on (−∞, ξ₀] gives a limit
  of g at −∞.
* `spiral_of_exp_rate`, `spiral_of_backward_attraction`: |B − 1| ≤ C e^{μξ}, or the
  attraction inequality with B* = 1 and μ > 0, gives Θ(ln ρ) + ln ρ → c as ρ → 0⁺, the
  spiral statement of L4 for the polar angle Θ.

Not proved, and this is the actual content of L4: that the Betz sheet satisfies the
attraction inequality near the edge, or any ODE there. The first-order formula is
derived for small B and slow variation; near B = 1 a perturbation ~e^{μξ} with μ ≈ 1
has B″ as large as B′, and B″ is neglected, so the numerical slope of the formula at
B = 1 (about +0.98) is not reliable. The correct linearisation is the mode problem of
`NeutralModes`, of which only the absence of neutral modes is proved. Also open: that
the sheet stays near B = 1 up to the edge, and the connection of Θ with
`SchmidtSparenbergEdge F` for a flow F.

## Addendum: a stagnation point of the wake-side flow on the sheet (`BADE/StagnationPoint.lean`)

`CounterFlow` shows that the one-sided velocities on the sheet are collinear,
v⁻ = c v⁺, and that each sheet point is a wake-side stagnation point (c = 0),
co-directional (c > 0) or opposed (c < 0). In the Schmidt–Sparenberg edge state they are
opposed (c = −e^(−π)); in the far wake they are co-directional. Between the two the
intermediate value theorem gives a stagnation point. Proved (no `sorry`):

* `exists_zero_of_sign_change`, `exists_last_zero_of_sign_change`: a function continuous
  on [a, b] with f(a) < 0 < f(b) has a zero in (a, b), and a largest one t with f > 0
  on (t, b].
* `exists_stagnation_of_sign_change`: scalar form for a general load. With
  V_out ≥ 0, V_out² − V_in² = λ² and the signed wake speed V_in continuous, negative at
  one end and positive at the other, there is a point with V_in = 0, V_out = λ, mean
  (V_out + V_in)/2 = λ/2 and strength V_out − V_in = λ.
* `Flow.signedWake`: the component of v⁻ along v⁺, equal to c|v⁺|
  (`Flow.signedWake_eq_coeff`); continuous where v⁺, v⁻ are continuous and v⁺ ≠ 0
  (`Flow.continuousOn_signedWake`). `Flow.values_at_stagnation`: where v⁻ = 0,
  |v⁺| = γ = 2√2/3 and the signed mean is √2/3.
* `Flow.exists_stagnation_on_sheet`, `IsBetzFlow.exists_stagnation_on_sheet`: on a
  parameter interval [s₁, s₂] of the sheet, with v⁺, v⁻ continuous, opposed at s₁ and
  co-directional at s₂, there is an outermost wake-side stagnation point t in (s₁, s₂),
  with the values above, and the velocities are co-directional on (t, s₂]. For a Betz
  flow with the position of the sheet the jump 8/9 and collinearity are proved.
* `IsBetzFlow.exists_stagnation_of_edge_counterflow`: the same with "opposed at all
  sheet points close to the edge" in place of s₁. `IsBetzFlow.exists_stagnation_of_gamma`:
  the same with γ > 2√2/3 at s₁ and γ < 2√2/3 at s₂.

Hypotheses, not proved for any flow: continuity of v⁺ and v⁻ along the sheet; opposed
velocities near the edge (true in the Schmidt–Sparenberg model, `ss_counterDirectional`,
but `SchmidtSparenbergEdge` concerns the geometry of the sheet only); co-direction at some
point farther out (the far-wake values of `betz_far_wake` are not transferred to the
one-sided limits on the sheet). Not formalised: uniqueness of the stagnation point (the
manuscript in preparation counts zeros with the argument principle for q̄²), and its
position. The BADE conjecture is not proved.

## Addendum: the sheet lies on the streamline ψ = ψ(E) (`BADE/SheetStreamline.lean`)

Until now the position of the sheet on a streamline was assumed: it is the field
`IsStreamFunction.sheet : ψ(Γ(s)) = ψe` for all s > 0 (in `BetzCore` part of the field
`stream`, i.e. of L1). Here it is derived. The field is replaced by a regularity
hypothesis on ψ, and the value is identified as ψe = ψ(E). Proved (no `sorry`):

* `fderiv_apply_of_agree`, `fderiv_tangent_eq_zero`: if ψ is C¹ up to the sheet from
  one side, its gradient at Γ(s) is the one-sided limit of (−r v, r u), i.e. r times the
  one-sided velocity turned by a right angle. The one-sided velocity is tangential
  (`sheet_tangentPlus`, `sheet_tangentMinus`), so the gradient is normal to the sheet.
* `hasDerivAt_psi_along_sheet`: d/ds ψ(Γ(s)) = 0 for s > 0.
* `psi_sheet_eq_edge`: ψ(Γ(s)) = ψ(E) for all s > 0 (constancy on (0, ∞), and
  Γ(s) → E for s → 0⁺ with the continuity of ψ).
* `IsStreamFunctionOffSheet.toIsStreamFunction`: `IsStreamFunction F ψ (ψ E)`;
  `BetzCore.of_offSheet`: `BetzCore` with ψe = ψ(E), without assuming the field `sheet`.

Named hypotheses, not proved for any flow: `IsStreamFunctionOffSheet` (the fields of
`IsStreamFunction` without `sheet`: continuity on r ≥ 0, ∂ψ/∂r = r u, ∂ψ/∂x = −r v in
the fluid region, ψ = 0 on the axis) and `SheetOneSidedC1`: near every sheet point Γ(s)
there is a C¹ function φ on an open set that agrees with ψ on the sheet near Γ(s) and with
ψ near the points Γ(s) + ε n(s) of the fluid region for all small ε > 0, or for all small
ε < 0 (one side suffices, and the side may change along the sheet). This hypothesis is of
a different kind from the field it replaces: it says nothing about where the sheet is,
only that ψ is a classical function up to it from one side. It is not logically weaker:
the field `sheet` and the other fields of `IsStreamFunction` do not imply it. The
smoothness of the sheet itself (C² for s > 0, `sheet_smooth`) remains a field of
`IsBetzFlow` and is not derived. L1–L4 are unchanged. The BADE conjecture is not proved.

## Addendum: the circulation density of the sheet has a fixed sign (`BADE/FixedSignOfGammaOnSheet.lean`)

The strength γ = |v⁺ − v⁻| (`Flow.gamma`) is a magnitude. For vortex-sheet theory (a sign
condition in the spirit of Delort) the relevant quantity is the signed circulation density,
the tangential component of the jump, `Flow.signedGamma s = (v⁺ − v⁻)·Γ′(s)/|Γ′(s)|`.
Proved (no `sorry`):

* `Flow.jump_dot_velPlus_pos`: with the jump 8/9 and v⁻ = c v⁺,
  (v⁺ − v⁻)·v⁺ = (1 − c)|v⁺|² > 0 for either sign of c: the jump points along the outer
  velocity, also where the wake-side flow is opposed.
* `IsBetzFlow.velPlus_parallel_tangent`: v⁺ is a multiple of the tangent Γ′(s).
  `Flow.signedGamma_pointwise`, `IsBetzFlow.signedGamma_pointwise`: at every sheet point of
  a Betz flow with the position of the sheet, γ > 0, |signedGamma| = γ, and signedGamma has
  the sign of the tangential component v⁺·Γ′(s), which does not vanish.
* `fixed_sign_of_ne_zero`: a continuous nowhere vanishing function on a preconnected set
  has one sign. `IsBetzFlow.continuousOn_tangent`: Γ′ is continuous for s > 0 (the sheet is C²).
* `IsBetzFlow.signedGamma_fixed_sign_on`, `IsBetzFlow.signedGamma_fixed_sign`: if v⁺ is
  continuous along the sheet (or along a connected piece of it), there is one σ = ±1 with
  signedGamma = σ γ and γ > 0 there, including the counter-flow region near the edge.
  `IsBetzFlow.signedGamma_eq_gamma_of_one_point`: if v⁺·Γ′ > 0 at one point, then
  signedGamma = γ > 0 everywhere. `IsBetzFlow.signedGamma_same_sign_counter_co`: at a
  counter-directional and a co-directional point the signed densities have the same sign,
  so the change of orientation of the wake-side flow at the stagnation point does not change
  the sign of the vorticity.

Named hypotheses, not proved for any flow: the position of the sheet (as in `CounterFlow`)
and the continuity of v⁺ along the sheet (continuity of v⁻, needed in `StagnationPoint`, is
not used). Scope: this is a statement about a flow that is assumed to exist. It does not
prove existence (L1): a compactness argument for vortex sheets would need the fixed sign
uniformly for approximating flows, Delort's theorem concerns the planar initial value
problem rather than this steady axisymmetric problem with a disc force, and a weak solution
with measure vorticity would not yet place the sheet on the streamline ψ = ψ(E). The
overall sign of the azimuthal vorticity depends on conventions (normal, orientation of s).
L1–L4 are unchanged. The BADE conjecture is not proved.

## Addendum: existence L1 split into a regularised problem and a limit (`BADE/RegularizedLoading.lean`)

Idea: smooth the pressure jump towards the edge, Δp(r) = (4/9)·g(r) with a load profile
g that is C¹, non-increasing, 0 ≤ g ≤ 1 and g(1) = 0 (`LoadProfile`; example
g_ε(r) = 1 − exp(−(1 − r)/ε), `expLoad`), and let g → 1 on [0, 1). For fixed g the sheet
becomes a vortex layer: behind the disc the head of the streamline that crossed the disc at
radius R(ψ) is H(ψ) = H₀ − (4/9) g(R(ψ)), and L ψ = r² H′(ψ) in the wake, L ψ = 0 outside,
with L = ∂²_r − r⁻¹∂_r + ∂²_x (`stokesL`). There is no free boundary for fixed g. L1 is split
into three named open statements:

* `RegularizedBetzFlow g H₀ R ψ ψE`: one such flow. **Strong assumptions** are built in:
  the trace ψ(0, ·) is strictly increasing on [0, 1] (no reverse flow through the disc,
  `disc_through`), and the head is H(ψ) in the whole wake (`eq_wake`), which is the formal
  content of "no closed streamlines in the wake". `UniformBounds`: local energy (S1), speed
  away from the vortex layer and the edge (S2), local mass of the vorticity (S3),
  c ≤ ψE ≤ Cψ (S4). No Lipschitz bound up to the edge (that is L2), nothing on the shape of
  the sheet at the edge (that is L4).
* `OpenRegularizedExistence gfam` (L1a): for all small ε a regularised flow with load
  `gfam ε` exists, with bounds independent of ε.
* `OpenSheetCompactness gfam` (L1b-i): along a sequence εₙ → 0 the stream functions converge
  locally uniformly to a limit that is L-harmonic off the level set {x ≥ 0, ψ = ψE}
  (`SheetLimit`).
* `OpenSheetStructure gfam` (L1b-ii): such a limit is the stream function of a flow
  satisfying `BetzCore` (C² sheet from the edge, one-sided velocities, jump, far wake). This
  is the hard part: a two-phase compactness theorem in which the jump condition passes to
  the limit.

Proved (no `sorry`): `openExistence_of_regularized` (L1a ∧ L1b-i ∧ L1b-ii ⊢ L1) and
`BADE_of_regularized` (the reduction theorem with L1 replaced by the three statements);
`RegularizedBetzFlow.stokesL_nonneg`: with g′ ≤ 0 and R′ ≥ 0 the vorticity in the wake has
one sign (L ψ ≥ 0), the input a Delort-type argument needs; `headOf_monotoneOn`,
`headOf_hasDerivAt`, `headOf_total`, `headOf_total_le`: the head is monotone in ψ and varies
across the wake by (4/9)·g(0) ≤ 4/9; `expLoad_loadProfile`, `expLoad_hasDerivAt`,
`expLoad_tendsto_one`, `expLoad_approx`, `expLoad_total_tendsto`: g_ε is a load profile,
g_ε → 1 on [0, 1), and the total variation of the head tends to the Betz value 4/9.

Scope: none of L1a, L1b-i, L1b-ii is proved. Rigorous existence results with a head function
H(ψ) take H from upstream data (jets with vorticity) or prescribe the vorticity function
(vortex rings); none found couples H to the trace of ψ on an interior surface. Vortex layer
to vortex sheet limits are known for closed sheets only, not for a sheet that starts at an
edge. Whether a regularised flow without reverse flow through the disc and without closed
streamlines exists is not known. L2–L4 are unchanged. The BADE conjecture is not proved.

## Addendum: the far wake of the regularised flow (`BADE/RegularizedFarWake.lean`)

Far downstream the regularised flow of `RegularizedLoading` is expected to be parallel,
ψ(x, r) → Φ(r), with axial speed u(r) = Φ′(r)/r. With the pressure equalised to the
ambient value and Bernoulli along streamlines, u²/2 = H(Φ(r)), i.e. with the upstream
normalisation H₀ = 1/2

  u(r)² = 1 − (8/9)·g(R(Φ(r))),

where R(Φ(r)) is the radius at which the streamline crossed the disc. These facts are a
**named hypothesis** (`FarWakeProfile`: positive axial speed in the wake, Bernoulli with
zero pressure, unit stream outside the wake radius rw, H₀ = 1/2; `FarWakeBernoulli ψ`: ψ
converges to such a profile). They are not derived from the Euler equations here.

Proved (no `sorry`), for every load profile g, hence uniformly in ε for g_ε:

* `FarWakeProfile.farSpeed_sq`, `third_le_farSpeed`, `farSpeed_le_one`, `farSpeed_outer`:
  the profile above, 1/3 ≤ u ≤ 1 in the wake and u = 1 outside.
* `FarWakeProfile.wakeRadius_sq_bounds` (mass conservation): 2 ψE ≤ rw² ≤ 6 ψE.
* `RegularizedBetzFlow.wakeRadius_bounds`, `RegularizedBetzFlow.farWake_radius_bounds`,
  `regularizedFamily_wakeRadius_bounds`: with S4 (c ≤ ψE ≤ Cψ) the wake radius satisfies
  2c ≤ rw² ≤ 6 Cψ, a far-wake bound independent of the regularisation; the radius in the
  field `far_wake` of `RegularizedBetzFlow` is that of the Bernoulli profile
  (`FarWakeProfile.radius_unique`).
* `FarWakeProfile.flux_le_of_crossing_le`: if all streamlines in (0, r₁) crossed the disc
  inside radius ρ₁, then 2 Φ(r₁) ≤ U(ρ₁)·r₁² with U(ρ₁) = √(1 − (8/9) g(ρ₁)) (`speedOf`).
* Limit ε → 0 for g_ε = `expLoad ε`: `farSpeed_tendsto_third` (on streamlines that crossed
  the disc inside a fixed radius ρ₁ < 1 the far-wake speed tends to 1/3; with
  `farSpeed_outer` this is the Betz profile, 1/3 inside and 1 outside);
  `wakeRadius_limit_ge`, `wakeRadius_limit_le`, `wakeRadius_limit_betz` (if rw_ε → rw₀,
  ψE_ε → ψE₀ and the flux inside the crossing radius ρ₁ tends to ψ₁, then
  6 ψ₁ ≤ rw₀² ≤ 6 ψE₀; if the flux through the annulus ρ₁ < r < 1 of the disc vanishes in
  the limit, rw₀² = 6 ψE₀, the Betz relation, ψE₀ = 1/3 and rw₀ = √2 for Betz).

Scope: that a regularised flow has such a far wake is part of L1a and stays a hypothesis;
that the flux through the outer annulus of the disc vanishes as ε → 0 is not proved. L1a,
L1b-i, L1b-ii and L2–L4 are unchanged. The BADE conjecture is not proved.

## Addendum: the limit vorticity sits on the level set ψ = ψE (`BADE/VorticitySupportLimit.lean`)

Measure-theoretic part of L1b-i. Suppose along εₙ → 0 the stream functions ψₙ converge
locally uniformly on the closed half plane to ψ, ψEₙ → ψE, the vorticity measures μₙ
converge vaguely to μ, and the mass of μₙ outside the layers {x ≥ 0, |ψₙ − ψEₙ| ≤ δₙ} tends
to 0 on compact sets for some δₙ → 0 (`LayerConcentration`). Then μ vanishes off
{x ≥ 0, r ≥ 0, ψ = ψE} (`measure_off_sheet_eq_zero`, proved; no equation is used). Exact
support of the vorticity in the layers is a special case (`layerConcentration_of_support`);
it does not hold for g_ε, whose vorticity is positive, though exponentially small, in the
whole wake, which is why the hypothesis is stated for the mass outside the layer.

L1b-i (`OpenSheetCompactness`) is reduced to three named statements:

* `OpenVorticityCompactness gfam` (K, open): a sequence εₙ → 0 along which the stream
  functions converge locally uniformly, the vorticity measures `vortMeasure` (density
  L ψ / r) converge vaguely to a locally finite ν, the limit solves L ψ = r ν weakly in the
  open half plane (`WeakStokes`, with the formal adjoint `stokesLAdj`), and the limit has
  unit speed upstream.
* `OpenLayerConcentration gfam` (C, open): along every sequence εₙ → 0 the vorticity
  concentrates at the edge streamline in the sense above.
* `StokesWeylLemma` (W): a continuous weak solution of L ψ = 0 on an open subset of the open
  half plane is C² there and solves L ψ = 0 classically. This is standard elliptic
  regularity (L is elliptic with smooth coefficients off the axis) but is not formalised;
  `Weyl` proves the case of the Laplacian.

Proved (no `sorry`): `measure_off_sheet_eq_zero`, `layerConcentration_of_support`,
`weakStokes_zero_off_sheet` (ν null off the level set gives the weak equation L ψ = 0 on
{r > 0} without {x ≥ 0, ψ = ψE}), `isOpen_offSheet`, `openSheetCompactness_of_vorticity`
(K ∧ C ∧ W ⊢ L1b-i), `BADE_of_regularized_vorticity` (the reduction theorem with L1b-i
replaced by K, C, W).

Scope: K, C and W are not proved. K contains the passage of the weak equation to the limit
and the uniform upstream behaviour; C needs control of the inverse trace R near ψE uniformly
in ε. L1a, L1b-ii and L2–L4 are unchanged. The BADE conjecture is not proved.

## What is open

* Existence of the global flow (T9). This is an open research problem. A possible route
  via smooth loading is split into L1a, L1b-i, L1b-ii (`RegularizedLoading`); the far wake
  of the regularised flow is bounded independently of the regularisation, under a named
  Bernoulli hypothesis (`RegularizedFarWake`); L1b-i is reduced to compactness, concentration of
  the vorticity at the edge streamline and the Weyl lemma for L (`VorticitySupportLimit`).
* Item 2 for the global flow (T6): the jump condition for a blow-up limit (proved at
  every scale and conditionally in the limit; existence and harmonicity off the
  limit sheet are proved), the shape of the sheet of a limit, and independence of the limit of the
  sequence. The spiral cannot be an energy minimiser, so the standard theory of
  free boundaries does not apply directly.
* The hypotheses of `BADEHypotheses`: position of the sheet, speed bound,
  existence of a stream function (that the sheet lies on the streamline ψ = ψ(E)
  follows from one-sided C¹ regularity of ψ, `SheetStreamline`), parallel-jet behaviour of the far wake, the
  axial momentum balance. It is not proved that they can be satisfied together.

## Contents

* `BADE/` – the library (43 modules, about 12500 lines), `BADE.lean` – its root.
* `Axioms.lean` – `#print axioms` for the main results.
* `DEPENDENCIES.md` – diagrams of the theorems, conjectures and hypotheses and how
  they depend on each other.
* `STAND.md` – working log and detailed state (in German).
* `Notizen/` – paper calculation for the linearised edge problem and two
  Python scripts that check it numerically.
* `EdgeSingularity/` – an older, independent Lean project (Lean 4.34.0) on the
  edge singularity.
* `build-pruefen.bat` – build script for Windows (builds module by module).

## Build

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

## Remarks

The Lean code was generated with the AI assistant Claude (Anthropic) and is
checked by the Lean kernel. Several files refer to sections of a manuscript in
preparation on the actuator disc; the statements formalised here are
self-contained.

## Citation

A. P. Schaffarczyk, *BADE: the edge of the Betz actuator disc formalised in Lean 4*,
Zenodo, https://doi.org/10.5281/zenodo.24775307 (all versions; v0.1.0:
https://doi.org/10.5281/zenodo.24775308; the DOI of each later version is listed on
the Zenodo page). See `CITATION.cff`.

## Licence

Apache-2.0, see `LICENSE`.
