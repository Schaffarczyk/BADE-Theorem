# BADE – theorems, conjectures and their dependencies

Three diagrams: the global flow up to the BADE conjecture, the local edge problem, and
the adiabatic law. State of v0.3.0.

Legend

* green, solid frame – theorem, proved in Lean (no `sorry`);
* red, thick frame – conjecture (stated with `sorry`, or an open part of the conjecture);
* grey, dashed frame – hypothesis: a named, unproved input of a theorem;
* solid arrow – is used in the proof;
* dashed arrow – supports, but does not prove.

T0–T9 is the numbering of `README.md`.

## 1. The global flow

```mermaid
flowchart TD
  bern["Bernoulli from Euler (T0)<br/>Bernoulli"]:::thm
  pos["Position of the sheet<br/>outer_side, wake_side"]:::hyp
  spd["Speed bound M<br/>sheet_speed, edge_speed"]:::hyp
  psi["Stream function exists<br/>IsStreamFunction"]:::hyp
  far["Parallel jet, axial momentum<br/>far_wake, froude"]:::hyp

  jump["Jump 8/9 on the sheet (T1)<br/>sheet_jump_betz_of_position"]:::thm
  gam["Bounds on the sheet strength (T2)<br/>gamma_bounds_betz"]:::thm
  wake["Far wake: r_w = √2, u_w = 1/3 (T7, T8)<br/>betz_far_wake_of_flow"]:::thm
  cp["BadeCp: c_P = 4 b ψ_e<br/>PowerCoefficient"]:::thm
  psij["Jump of |∇ψ|² = (8/9) r²<br/>sheet_jump_psi"]:::thm

  cond["BADE_conditional<br/>items 1, 3, 4 for a given flow"]:::thm
  edge["Spiral edge of the global flow (T6)<br/>item 2, open"]:::conj
  red["BADE_reduction<br/>conjecture follows from existence"]:::thm
  bade["BADE conjecture<br/>open: existence of the flow (T9)"]:::conj

  bern --> jump
  pos --> jump
  jump --> gam
  spd --> gam
  bern --> wake
  psi --> wake
  far --> wake
  psi --> cp
  jump --> psij
  psi --> psij
  jump --> cond
  gam --> cond
  wake --> cond
  cond --> red
  edge --> red
  red --> bade

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

`BadeCp` needs only the stream function: the power coefficient of the uniformly loaded
disc is fixed by the flux ψ_e through the disc and does not use the jump, the far wake
or the edge. With the far-wake value 2ψ_e = 2/3 it gives c_P = 16/27.

## 2. The local edge problem

```mermaid
flowchart TD
  ss["Schmidt–Sparenberg spiral is an exact solution (T3)<br/>SchmidtSparenberg, PowerLawUniqueness"]:::thm
  bnd["Velocity bounded, no limit at the edge (T4)<br/>ssVel_sheet_bounded_no_limit"]:::thm
  rig["Rigidity among logarithmic spirals<br/>spiral_rigidity"]:::thm
  neu["No neutral modes of the linearised problem<br/>no_neutral_modes"]:::thm
  lim["Planar edge problem is the limit problem<br/>blowup_limit_planar"]:::thm
  edge["Spiral edge of the global flow (T6)<br/>item 2, open"]:::conj

  nolim["No one-sided velocity limits at the edge (T5)<br/>not_gradLimitsAtEdge"]:::thm
  cone["No cone with the full jump (T5)<br/>cone_nonexistence"]:::thm
  hyp["Blow-ups are cones<br/>EdgeConeHypothesis (Weiss monotonicity)"]:::hyp
  nomin["The edge flow is not a minimiser<br/>no_edgeMinimizer_finiteSlope"]:::thm

  ss --> bnd
  ss --> rig
  ss -.-> neu
  rig -.-> edge
  neu -.-> edge
  lim -.-> edge
  nolim -.-> edge
  cone --> nomin
  hyp --> nomin

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

The red box is the same as in diagram 1. Nothing here proves it: the local results are
statements about the scale-free planar problem and are not connected to the global flow
by a proved theorem. `no_neutral_modes` is a statement about the linearisation around
the spiral; its Lean file does not import the spiral.

## 3. The adiabatic law

```mermaid
flowchart TD
  fo["First-order formula<br/>bracket h + B′K, not derived"]:::hyp
  lim["Limit B → 0: B′/B³ → −2, M → ½ coth(2πB)<br/>adiabatic_first_order, adiabatic_first_order_M"]:::thm
  int["Integral of the law: 1/B² = 4 ln(ρ/ρ_s)<br/>adiabatic_integral, adiabatic_solution"]:::thm
  coth["coth law = product relation; tanh law has leading term −2B³<br/>coth_law_product, tanhRate_leading"]:::thm
  inner["Inner problem: B′/B³ → −2 far from the edge<br/>adiabatic_inner_conjecture"]:::conj
  betz["Betz sheet, c₁ &lt; ρ &lt; c₂: |B′/B³ + 2| ≤ 12 B²<br/>adiabatic_betz_conjecture"]:::conj
  ex["Existence of the flow (T9)<br/>open"]:::conj

  fo --> lim
  lim -.-> inner
  inner -.-> betz
  ex --> betz

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

The two boxes without arrows are proved consistency statements about the law itself;
they do not depend on the first-order formula.

## What is missing

In none of the three diagrams does a solid arrow lead from a green box into a red one.
The gap is the same everywhere: the existence of the global flow (T9), and the step from
the local statements at the edge to the sheet of the global flow (T6).
