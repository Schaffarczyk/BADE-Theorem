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

## What is proved towards L4, assuming L2

* Rescalings Ψ_ρ(X) = (ψ(E + ρX) − ψ_e)/ρ are compact; limits Ψ₀ exist (`GlobalBlowUp`).
* Every limit is harmonic off the limit sheet (`BlowUpEquation`, Weyl's lemma in `Weyl`).
* At every scale the jump is exact; it passes to Ψ₀ **if** the one-sided gradients
  converge (`BlowUpJump`). Non-degeneracy / C¹ convergence up to Γ is open.
* No one-homogeneous cone carries the full jump 8/9 at E (`ACFFunctional`, Theorem 4 of a
  manuscript in preparation), so blow-ups at E cannot be homogeneous in the usual sense.
* For an exactly log-spiral sheet the Schmidt–Sparenberg flow is the only solution
  (`SpiralRigidity`); the linearised problem has no neutral modes (`NeutralModes`).

## Questions to an expert in free boundaries

1. **L2.** Does Lipschitz regularity at E follow from known two-phase theory
   (Alt–Caffarelli–Friedman type), given that the jump term is cut off at the disc plane?
2. **L4.** Is there a monotonicity formula at E adapted to *discretely* self-similar
   (spiralling) blow-ups, since homogeneous cones are excluded?
3. **L1.** Is a variational approach (minimiser of an ACF-type functional, Eq. (11) of
   the manuscript) a realistic route to existence with a far wake?

Repository: https://github.com/Schaffarczyk/BADE-Theorem — statements in
`BADE/Reduction.lean`, history in `STAND.md`.
