# BADE – theorems, conjectures and their dependencies

Four diagrams: the global flow up to the BADE conjecture, the blow-up limits at the edge
of the global flow, the local edge problem, and the adiabatic law. State of v0.7.0.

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
  prod["Product bound V⁺V⁻ ≤ P on the sheet,<br/>or pressure bounded below"]:::hyp

  jump["Jump 8/9 on the sheet (T1)<br/>sheet_jump_betz_of_position"]:::thm
  gam["Bounds on the sheet strength (T2)<br/>gamma_bounds_betz"]:::thm
  wake["Far wake: r_w = √2, u_w = 1/3 (T7, T8)<br/>betz_far_wake_of_flow"]:::thm
  cp["BadeCp: c_P = 4 b ψ_e<br/>PowerCoefficient"]:::thm
  psij["Jump of |∇ψ|² = (8/9) r²<br/>sheet_jump_psi"]:::thm
  sb["Speed bound from product or pressure bound<br/>sheet_speed_of_product, speedBound_of_pressure"]:::thm

  cond["BADE_conditional<br/>items 1, 3, 4 for a given flow"]:::thm
  lfour["Open statements L1–L4<br/>existence, Lipschitz at the edge,<br/>axial momentum, spiral edge (item 2)"]:::conj
  red["BADE_of_open_statements<br/>conjecture follows from L1, L2, L3, L4"]:::thm
  bade["BADE conjecture<br/>open: L1–L4"]:::conj

  bern --> jump
  pos --> jump
  jump --> gam
  spd --> gam
  prod --> sb
  pos --> sb
  bern --> sb
  sb -.-> spd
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
  lfour --> red
  red --> bade

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

`BadeCp` needs only the stream function: the power coefficient of the uniformly loaded
disc is fixed by the flux ψ_e through the disc and does not use the jump, the far wake
or the edge. With the far-wake value 2ψ_e = 2/3 it gives c_P = 16/27.

`BADE_of_open_statements` (`Reduction.lean`) rearranges the older `BADE_reduction`: the
hypotheses of `BADE_conditional` are split into existence (L1) and three statements
about every solution (L2 Lipschitz regularity up to the edge, L3 the axial momentum
balance, L4 the spiral state at the edge). The grey boxes above are what L1–L3 have to
deliver; L4 is item 2 of the conjecture.

`SpeedBound.lean` reduces the speed bound: with the position of the sheet, a bound P on
the product of the two speeds on the sheet gives both speeds at most √(P + 8/9), and a
speed bound on the sheet and near the edge exists if and only if the pressure is bounded
below there. The arrow into "Speed bound M" is dashed because the product bound and the
pressure bound are themselves unproved, and the product bound concerns only the sheet.

## 2. The edge of the global flow: blow-up limits

```mermaid
flowchart TD
  hyp["Speed bound M; sheet meets lines countably<br/>edge_speed, SheetMeetsLinesCountably"]:::hyp
  lip["ψ is Lipschitz near the edge<br/>psi_lipschitz_box"]:::thm
  ex["Blow-up limits Ψ₀ exist<br/>global_blowUp_exists"]:::thm
  weak["Ψ₀ weakly harmonic off the limit sheet<br/>blowUp_limit_weakHarmonic"]:::thm
  weyl["Weyl's lemma: weakly harmonic ⇒ harmonic<br/>weyl_lemma"]:::thm
  harm["Ψ₀ harmonic off the limit sheet<br/>blowUp_limit_harmonic"]:::thm
  edge["Spiral edge of the global flow (T6)<br/>item 2 = L4, open"]:::conj
  spir["Ψ₀ = 0 on a logarithmic spiral<br/>blowUp_spiral_exists"]:::thm
  pos["Position of the sheet<br/>outer_side, wake_side"]:::hyp
  scale["Jump 8/9 at every scale<br/>rescaled_sheet_jump"]:::thm
  conv["Jump passes to the limit if the one-sided gradients converge<br/>blowUp_jump_of_convergence"]:::thm
  jump["Jump 8/9 for the limit Ψ₀<br/>blowUp_jump_conjecture"]:::conj

  hyp --> lip
  lip --> ex
  ex --> weak
  weak --> harm
  weyl --> harm
  ex --> spir
  edge --> spir
  pos --> scale
  scale --> conv
  conv -.-> jump

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

The arrow from the red box into `blowUp_spiral_exists` means that item 2 is a hypothesis
of that theorem, not a consequence. Harmonicity holds on open sets that the rescaled
sheets and disc eventually avoid; which sets these are is not proved. The jump for the
limit needs convergence of the one-sided gradients (non-degeneracy, C¹ convergence up to
the sheet), which is open.

## 3. The local edge problem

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

The red box is item 2 of the conjecture (L4 in diagram 1). Nothing here proves it: the local results are
statements about the scale-free planar problem and are not connected to the global flow
by a proved theorem. `no_neutral_modes` is a statement about the linearisation around
the spiral; its Lean file does not import the spiral.

## 4. The adiabatic law

```mermaid
flowchart TD
  fo["First-order formula from the Plemelj integral<br/>plemeljBase_eq, plemeljFirst_eq"]:::thm
  lim["Limit B → 0: B′/B³ → −2, M → ½ coth(2πB)<br/>adiabatic_from_plemelj, adiabatic_from_plemelj_M"]:::thm
  int["Integral of the law: 1/B² = 4 ln(ρ/ρ_s)<br/>adiabatic_integral, adiabatic_solution"]:::thm
  coth["coth law = product relation; tanh law has leading term −2B³<br/>coth_law_product, tanhRate_leading"]:::thm
  inner["Inner problem: B′/B³ → −2 far from the edge<br/>adiabatic_inner_conjecture"]:::conj
  betz["Betz sheet, c₁ &lt; ρ &lt; c₂: |B′/B³ + 2| ≤ 12 B²<br/>adiabatic_betz_conjecture"]:::conj
  ex["Existence of the flow (L1, T9)<br/>open"]:::conj

  fo --> lim
  lim -.-> inner
  inner -.-> betz
  ex --> betz

  classDef thm fill:#EAF3DE,stroke:#3B6D11,stroke-width:1px,color:#173404
  classDef conj fill:#FCEBEB,stroke:#A32D2D,stroke-width:3px,color:#501313
  classDef hyp fill:#F1EFE8,stroke:#5F5E5A,stroke-width:1px,stroke-dasharray:5 4,color:#2C2C2A
```

The two boxes without arrows are proved consistency statements about the law itself;
they do not depend on the first-order formula. The first-order formula (bracket
h + B′K) is derived from the Plemelj representation to first order in B′; the terms
neglected there (B′², B″, the sheet far from the point considered) are not bounded.

## What is missing

In none of the four diagrams does a solid arrow lead from a green box into a red one.
The gap is the four open statements of diagram 1: existence of the global flow (L1, T9),
Lipschitz regularity up to the edge (L2), the axial momentum balance (L3) and the spiral
state at the edge (L4, T6). Towards L4 the open step is the jump condition for the
blow-up limit.
