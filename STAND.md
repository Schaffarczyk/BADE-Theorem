# BADE – Arbeitsprotokoll und Stand (deutsch)

Chronologisches Protokoll der Formalisierung; die Kurzbeschreibung steht in `README.md`. Der erste Abschnitt ist der Stand vom 27.11.2026, die Nachträge führen bis zum aktuellen Stand.

## Bausteine 1 bis 3 (Stand 27.11.2026)

Lean 4.35.0, Mathlib v4.35.0. Kein `sorry`; Axiome nur `propext`, `Classical.choice`, `Quot.sound`.

Das BADE-Theorem selbst ist **nicht** bewiesen. Bewiesen sind drei Bausteine:

| Datei | Inhalt | Status gegenüber BADE |
|---|---|---|
| `BADE/SchmidtSparenberg.lean` | Die Schmidt–Sparenberg-Spirale ist exakte Lösung des lokalen (ebenen, skalenfreien) Kantenproblems | Punkt 3, *falls* Punkt 2 gilt |
| `BADE/PowerLawUniqueness.lean` | Unter den Potenzansätzen q̄ = C ζ^(−a+iβ) mit Spiralschicht löst nur a = β = 1/2 das lokale Problem | stützt Punkt 2, beweist ihn nicht |
| `BADE/MomentumTheory.lean` | Fernnachlauf der Betz-Scheibe: u_w = 1/3, u_d = 2/3, r_w = √2 | Punkt 4, *falls* die Strömung existiert |
| `BADE/Betz.lean` | Zusammenfassung für Δp = 4/9 | |
| `BADE/Statement.lean` | BADE als formale Aussage (`BADE_conjecture`), Beweis `sorry` | **Vermutung**, nicht bewiesen; wird von `BADE.lean` nicht importiert |

## Hauptaussagen

- `ssPot_hasDerivAt`: dw/dζ = q̄ (Strömung wirbel- und quellenfrei abseits der Schicht).
- `strip_bijective`: Die geschlitzte Ebene ist das Bild des Streifens 0 ≤ ξ + θ < 2π unter exp, die Geschwindigkeit also eindeutig.
- `streamline_outer`, `streamline_wake`, `tangent_outer`, `tangent_wake`: Beide Seiten der Schicht sind Stromlinien; außen Abströmung von der Kante, auf der Nachlaufseite Zuströmung zur Kante.
- `speed_outer`, `speed_wake`, `speed_bounds`: Betrag V außen, e^(−π)·V auf der Nachlaufseite, überall zwischen beiden.
- `bernoulli_jump`: V_out² − V_in² = λ² in jedem Punkt der Schicht.
- `sheet_strength`: γ = (1 + e^(−π))·V, konstant.
- `betzV_sq`, `betzVin_sq`: V_out² = (8/9)/(1 − e^(−2π)), V_in² = (8/9)/(e^(2π) − 1).
- `powerLaw_unique`, `no_powerLaw_with_a_zero`: Eindeutigkeit im Potenzansatz.
- `betz_far_wake`, `betz_wake_radius_bounds`: r_w = √2, 1 < r_w < 3/2.

## Was fehlt

- Punkt 1: Existenz der globalen Strömung mit Wirbelschicht.
- Punkt 2: dass die Kante der globalen Lösung tatsächlich den Schmidt–Sparenberg-Zustand annimmt.
- Die Eindeutigkeit gilt nur innerhalb der Potenzansätze, nicht für beliebige lokale Lösungen.
- Die Bilanzen in `MomentumTheory.lean` sind Voraussetzungen, nicht aus den Euler-Gleichungen hergeleitet.

## Nachbauen

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean BADE/Statement.lean   # nur die Vermutung; meldet `sorry`
```

## Zur formalen Aussage (`Statement.lean`)

Entwurf, fachlich noch zu prüfen. Festlegungen, die von der Textfassung abweichen:

- Punkt 2 ist eine Grenzwertaussage für ρ → 0 (θ ± ln ρ → const), ohne Gültigkeitsradius.
- Die Schicht ist C² für s > 0, nicht in der Kante selbst, und nicht auf x > 0 beschränkt: eine Spirale um die Kante verlässt diesen Halbraum.
- Der Windungssinn (Vorzeichen σ) ist offen gelassen.
- Punkt 4 verlangt nur einen endlichen Grenzradius; die schärfere Form r → √2 steht als `WakeRadiusSqrtTwo` daneben.

## Nachtrag 28.11.2026: Theorem 4 des BoCoScha-Papers (cone non-existence)

| Datei | Inhalt | Status |
|---|---|---|
| `BADE/Theorem4.lean` | ODE-Kern: g'' + g = 0 auf dem geschlitzten Kreis; g' auf beiden Seiten der Schicht gleich, also kein Sprung λ_E² > 0; passiver Zweig antipodal; entarteter Nachlauf | bewiesen, kein `sorry` |
| `BADE/ConeReduction.lean` | Reduktion Ebene → Winkel-ODE: aus v(ρe^{iφ}) = ρ g(φ), Δv = 0 folgen g' = (1/ρ)∂_θ v, \|∇v\|² = g² + g'², g'' + g = 0; `theorem4_planar` | bewiesen, kein `sorry` |

- `theorem4`, `theorem4_betz`: Theorem 4 in ODE-Form (beide Fälle), speziell λ_E² = 8/9.
- `passive_ray_antipodal`: einzige innere Nullstelle θp = θs + π.
- `HomogeneousHarmonic.grad_sq`, `.hasDerivAt_gd`: Gradientenformel und Winkel-ODE aus der ebenen Funktion.
- `theorem4_planar`: Theorem 4 für die ebene Funktion (zwei Sektoren, ∇v stetig über den passiven Strahl).

Nicht formalisiert: der Schlusssatz von Theorem 4 über Minimierer von Gl. (11) (Blow-up-Theorie); der entartete Fall nur in ODE-Form.
Geprüft mit Lean 4.35.0 / Mathlib v4.35.0 zusammen mit den übrigen Modulen (`lake build`).

### Schlusssatz von Theorem 4, bedingte Fassung (`BADE/EdgeBlowUp.lean`)

- `BlowUpPrinciple`: die analytische **Voraussetzung** (nicht bewiesen): Bringt ein Minimierer die freie Grenze mit endlicher Steigung und vollem Sprung in die Kante, so existiert der volle Blow-up-Grenzwert v₀(z) = lim u(z₀ + r z)/r, ist abseits der beiden Strahlen C² und harmonisch, g und g' sind stetig bis auf die Strahlen fortsetzbar, ∇v₀ ist stetig über den passiven Strahl, und der Sprung über die Schicht ist λ_E² (oder die entartete Alternative).
- `IsBlowUp.homogeneous`: Ein-Homogenität von v₀ folgt aus der Existenz des vollen Grenzwerts (bewiesen, keine Annahme).
- `no_minimizer_enters_edge`, `no_minimizer_enters_edge_betz`: unter `BlowUpPrinciple` bringt kein Minimierer die freie Grenze so in die Kante (bewiesen, kein `sorry`).

Offen bleibt damit genau `BlowUpPrinciple` (Monotonieformel / Regularität der Blow-up-Grenzwerte für Gl. (11)).

### Schlusssatz von Theorem 4 mit dem konkreten Funktional (`BADE/ACFFunctional.lean`)

Meridianebene = ℂ mit z = Re, r = Im; Kante E = i; Polarwinkel um E von der +z-Achse aus.

- Definitionen nach Abschn. 6.1/6.2 des Papers: `J` (Gl. 11), `wake`, `Admissible`, `IsMinimizer`, `IsEdgeMinimizer`, `FiniteSlopeFullJump` (freie Grenze r = R(z) mit R(0) = 1, endlicher Steigung in 0 und Gl. (12) auf der Schicht).
- `EdgeBlowUpHypothesis b`: die **unbewiesene** Voraussetzung (Punkte (i)–(iii) + Lipschitz-Schranke + Weiss-Monotonie): ein Blow-up von v = Ψ − Ψ_e in E längs einer Folge existiert und ist ein ein-homogener Kegel mit Sprung λ_E² = −2b.
- `no_edgeMinimizer_finiteSlope`, `..._betz`: unter dieser Voraussetzung und b < 0 erfüllt kein Minimierer `FiniteSlopeFullJump` (bewiesen, kein `sorry`).
- `BlowUpPrinciple.toSeq`: die Fassung mit vollem Grenzwert aus `EdgeBlowUp.lean` impliziert die Folgenfassung.

Nicht formalisiert: Proposition 3 (Existenz/Regularität), Grenzwerte unter Ausschöpfung, und der Beweis von `EdgeBlowUpHypothesis`.

### Nachtrag 29.11.2026: Existenz des Blow-ups und Schichtstrahl (`BADE/BlowUpExistence.lean`)

- `exists_blowUpSeq_of_lipschitz`, `exists_blowUpSeq_of_lipschitzOn`: Ist u nahe z₀ Lipschitz mit u(z₀) = 0, so hat jede Radienfolge r_n ↓ 0 eine Teilfolge, längs der u(z₀ + r_n z)/r_n für jedes z konvergiert; der Grenzwert ist Lipschitz mit derselben Konstante (Arzelà–Ascoli von Hand: abzählbare dichte Menge, Diagonalfolge, Cauchy-Argument).
- `blowUp_eq_zero_on_sheetRay`, `blowUp_eq_zero_on_polar_ray`: Enthält die Nullstellenmenge einen Graphen r = R(z) mit R(0) = 1 und einseitiger Steigung s in 0, so verschwindet jeder Blow-up auf dem Strahl θ = arctan s.
- `IsEdgeMinimizer.lipschitzOn_ball`: Minimierer sind nahe der Kante Lipschitz (folgt hier aus der zulässigen Klasse).
- `EdgeConeHypothesis`: die **verkleinerte unbewiesene Voraussetzung** – jeder Lipschitz-Blow-up, der im Scheitel und auf dem Schichtstrahl verschwindet, ist ein ein-homogener Kegel mit Sprung −2b. Existenz ist nicht mehr Teil der Voraussetzung.
- `edgeBlowUpHypothesis_of_cone`, `no_edgeMinimizer_finiteSlope_of_cone`: Reduktion und Schlusssatz unter der kleineren Voraussetzung (bewiesen, kein `sorry`).

Offen in `EdgeConeHypothesis`: Homogenität (Weiss-Monotonie), Harmonizität abseits der Strahlen, passiver Strahl, Übertragung der Sprungbedingung auf den Blow-up.

### Nachtrag 30.11.2026: Unbedingter Satz – keine einseitig stetige Geschwindigkeit an der Kante (`BADE/EdgeC1.lean`)

Ohne Blow-up-Theorie, ohne Monotonieformel, ohne Minimalität. Voraussetzung `GradLimitsAtEdge Ψ`:

- (a) ∇Ψ hat in der Kante E je einen Grenzwert aus der äußeren Phase {Ψ > Ψ_e} und aus der inneren Phase {Ψ < Ψ_e};
- (b) die Niveaumenge {Ψ = Ψ_e} erreicht E über Punkte, in denen ∇Ψ stetig ist (passiver Zweig, wirbelfreie Staustromlinie stromauf).

Bewiesen (kein `sorry`):

- `gradLimits_eq`: aus (a) und (b) folgt, dass beide Grenzwerte gleich sind.
- `jump_tendsto_zero`, `no_gradLimits_of_sheet_jump`: Erreicht eine Schicht E über Punkte mit einseitigen Grenzwerten G_out, G_in von |∇Ψ|², so geht G_out − G_in → 0. Die Schicht ist hier eine beliebige Punktfolge, muss also kein Graph r = R(z) sein und darf sich um die Kante wickeln.
- `not_gradLimitsAtEdge`, `not_gradLimitsAtEdge_betz`: Trägt die freie Grenze r = R(z) den vollen Sprung −2b r² (Gl. 12) mit b ≠ 0 in die Kante (`FiniteSlopeFullJump`), so gilt `GradLimitsAtEdge` nicht. Speziell b = −4/9.
- `no_edgeMinimizer_gradLimits`: dieselbe Aussage für Minimierer von Gl. (11); die Minimalität geht in den Beweis nicht ein.

Bedeutung für BADE: Mit vollem Sprung an der Kante sind beschränkte u, v, γ nur möglich, wenn die Geschwindigkeit in E *keinen* einseitigen Grenzwert hat – wie bei der Schmidt–Sparenberg-Spirale (Betrag zwischen e^(−π)V und V, Richtung dreht unbegrenzt).

Einschränkungen: (b) ist Voraussetzung, nicht aus den Gleichungen hergeleitet. Die endliche Steigung aus `FiniteSlopeFullJump` wird nicht benutzt, nur R(0) = 1 und die Stetigkeit von R. Der Satz sagt nichts über Lösungen, deren Geschwindigkeit an der Kante beschränkt ist, aber keinen Grenzwert hat; dafür bleibt `EdgeConeHypothesis` offen.

### Lean-Dateien aus `Conway\lean` (verschoben am 30.11.2026)

Der Ordner `EdgeSingularity/` ist das frühere `AD-Code\Conway\lean` (September 2026): logarithmische Kantensingularität einer endenden Wirbelschicht (`EdgeSingularity.lean`) und Sparenbergs Translationssatz (`Translation.lean`). Eigenes Lake-Projekt mit eigener Toolchain (Lean 4.34.0), nicht Teil der Bibliothek `BADE`.

## Nachtrag 30.11.2026 (2): Zerlegung der BADE-Aussage und erste bewiesene Teile

`Statement.lean` ist geteilt: die Definitionen (`Flow`, `IsBetzFlow`, BADE 1–4) stehen jetzt ohne `sorry` in `BADE/FlowDefs.lean`; `Statement.lean` enthält nur noch die Vermutung. Die Kante heißt dort `edgePt` (statt `edge`, das in `ACFFunctional.lean` die Kante in ℂ ist).

### Zerlegung

| Teil | Aussage | Stand |
|---|---|---|
| T0 | Bernoulli entlang Stromlinien aus den Euler-Gleichungen | **bewiesen** (differentielle Form, `IsBetzFlow.head_transport`) |
| T1 | Gesamtdruck H = 1/2 stromauf, H = 1/2 − 4/9 im Nachlauf; Sprung \|v⁺\|² − \|v⁻\|² = 8/9 auf der Schicht | **bewiesen bis auf die Stromlinien-Topologie** (`Bernoulli.lean`, siehe Nachtrag 3) |
| T2 | Beschränkte Geschwindigkeit ⇒ γ ≤ 2M; mit Sprung c > 0: γ ≥ c/(2M) | **bewiesen** (`Flow.gamma_le`, `Flow.gamma_ge_of_jump`, `Flow.gamma_bounds_betz`) |
| T3 | Die Spirale ist exakte lokale Lösung mit beschränkter Geschwindigkeit und vollem Sprung | **bewiesen** (27.11., `SchmidtSparenberg.lean`) |
| T4 | Die Spiralgeschwindigkeit hat an der Kante keinen Grenzwert | **bewiesen** (`not_tendsto_ssVel_sheet`) |
| T5 | Voller Sprung + einseitige Grenzwerte von ∇Ψ an der Kante sind unvereinbar | **bewiesen** unter Voraussetzung (b) (`EdgeC1.lean`) |
| T6 | Die Kante der globalen Lösung ist im Spiralzustand (BADE 2) | offen – aber: für eine exakt logarithmisch-spiralige Schicht ist die Schmidt–Sparenberg-Strömung die **einzige** Lösung, ohne Selbstähnlichkeits- oder Beschränktheitsannahme (`SpiralRigidity.lean`, Nachtrag 7); das linearisierte Problem hat keine neutralen Moden (`NeutralModes.lean`, Nachtrag 8); offen bleibt die Schichtform im nichtlinearen Problem und der Übergang von der globalen Strömung zum lokalen Problem |
| T7 | Impuls- und Massenbilanz der Stromröhre (hM, hC) aus den Gleichungen | **teilweise**: Erhaltungsform und Rechteckbilanzen (`Balances.lean`, Nachtrag 4); hC und hB über die Stromfunktion hergeleitet (`StreamTube.lean`, Nachtrag 5); **hM offen** |
| T8 | Fernnachlauf r_w = √2 aus hB, hM, hC | **bewiesen** (27.11., `MomentumTheory.lean`) |
| T9 | Existenz der globalen Strömung (BADE 1) | offen – Kern des Theorems |

### Neue Sätze (`BADE/FlowParts.lean`, kein `sorry`)

- `IsBetzFlow.head_transport`: u ∂H/∂x + v ∂H/∂r = 0 mit H = p + (u² + v²)/2 in jedem Punkt des Strömungsgebiets. Folgt allein aus den beiden Euler-Gleichungen.
- `Flow.gamma_le`, `Flow.jump_le_gamma_mul`, `Flow.gamma_ge_of_jump`, `Flow.gamma_bounds_betz`: Für die Betz-Scheibe gilt bei Geschwindigkeiten ≤ M auf beiden Seiten 4/(9M) ≤ γ ≤ 2M. Der Sprung 8/9 ist hier Voraussetzung (T1 ist offen).
- `ssVel_sheet`, `not_tendsto_ssVel_sheet`, `ssVel_sheet_bounded_no_limit`: Auf der Außenseite der Spirale ist q̄ = V u₀ e^{iξ}, ξ = ln ρ; Betrag konstant V, kein Grenzwert für ρ → 0.

Offen bleiben T1, T6, T7 und T9. T1 ist der nächste erreichbare Schritt; T6 und T9 sind der eigentliche Inhalt des BADE-Theorems.

## Nachtrag 30.11.2026 (3): T1 – Bernoulli-Sprung auf der Schicht (`BADE/Bernoulli.lean`)

Kein `sorry`. Bewiesen:

- `IsBetzFlow.head_const_on_streamline`: H = p + (u² + v²)/2 ist längs jeder Stromlinie im Strömungsgebiet konstant (Integration von `head_transport`).
- `IsBetzFlow.head_upstream_line`: H → 1/2 für x → −∞ längs jeder Geraden r = const.
- `IsBetzFlow.head_eq_half_of_upstream`: H = 1/2 auf jeder Stromlinie, die von stromauf kommt.
- `DiscRegular.head_jump`, `IsBetzFlow.head_drop_across_disc`: H fällt längs jeder Stromlinie, die die Scheibe in einem Punkt außerhalb der Schicht durchquert, um 4/9.
- `IsBetzFlow.head_sheet_plus`, `head_sheet_minus`, `sheet_jump_of_head`: auf der Schicht ist |v⁺|² − |v⁻|² = 2 (H⁺ − H⁻).
- `IsBetzFlow.sheet_jump_betz`: mit H = 1/2 auf der +-Seite und H = 1/2 − 4/9 auf der −-Seite folgt |v⁺|² − |v⁻|² = 8/9.
- `IsBetzFlow.sheet_gamma_bounds_betz`: dann 4/(9M) ≤ γ ≤ 2M bei Geschwindigkeiten ≤ M.

`IsBetzFlow` ist dafür am 30.11.2026 um zwei Felder verschärft worden (`FlowDefs.lean`); die Vermutung verlangt damit etwas mehr von der Strömung:

- `upstream_uniform` (`UniformUpstream`): H → 1/2 stromauf gleichmäßig in r. Die Grenzwerte längs Geraden r = const reichen für gekrümmte Stromlinien nicht.
- `disc_regular` (`DiscRegular`): Geschwindigkeit und Druck haben an der Scheibe beidseitige Grenzwerte in der Ebene, in Scheibenpunkten, die nicht auf der Schicht liegen. (Eine Spirale um die Kante schneidet die Scheibenebene; dort ist die Geschwindigkeit nicht stetig.)

Die Gesamtdruck-Definition `Flow.head` steht jetzt ebenfalls in `FlowDefs.lean`.

Offen in T1 (Stromlinien-Topologie): dass jeder Punkt neben der +-Seite der Schicht auf einer Stromlinie von stromauf liegt, die die Scheibe verfehlt, und jeder Punkt neben der −-Seite auf einer, die die Scheibe genau einmal durchquert. In `sheet_jump_betz` gehen diese Aussagen als die beiden Voraussetzungen über H ein. Welche Seite der Schicht die äußere ist (+ oder −), hängt von der Durchlaufrichtung ab und ist in `IsBetzFlow` nicht festgelegt.

## Nachtrag 30.11.2026 (4): T7 – Bilanzen aus den Bewegungsgleichungen (`BADE/Balances.lean`)

Kein `sorry`. Bewiesen:

- Erhaltungsform, punktweise im Strömungsgebiet (r ist das Gewicht des rotationssymmetrischen Volumenelements):
  - `IsBetzFlow.div_mass`: ∂ₓ(r u) + ∂ᵣ(r v) = 0
  - `IsBetzFlow.div_momentum`: ∂ₓ(r (u² + p)) + ∂ᵣ(r u v) = 0
  - `IsBetzFlow.div_energy`: ∂ₓ(r u H) + ∂ᵣ(r v H) = 0
- `box_balance`: divergenzfreie Flüsse haben verschwindenden Nettofluss durch den Rand eines Rechtecks (aus dem Divergenzsatz von Mathlib).
- `IsBetzFlow.mass_balance_box`, `momentum_balance_box`, `energy_balance_box`: Für jedes Rechteck [x₁, x₂] × [r₁, r₂] der Meridianebene, das ganz im Strömungsgebiet liegt (ringförmiges Kontrollvolumen), verschwindet der Nettofluss von Masse, Axialimpuls (einschließlich Druckkraft auf den Stirnflächen) und Gesamtdruck.

Offen in T7: die Bilanzen für die Stromröhre selbst, also für Kontrollvolumina, die die Scheibe enthalten und von der Schicht berandet sind, und der Übergang zum Fernnachlauf. Dafür fehlen (i) der Divergenzsatz auf Gebieten mit der Schicht als Rand (Mathlib hat ihn nur für Quader), (ii) das Abklingen von Druck- und Geschwindigkeitsstörung fern der Scheibe, (iii) dass der Nachlauf zu einem Parallelstrahl wird. Erst damit folgen hM und hC aus `MomentumTheory.lean`.

## Nachtrag 30.11.2026 (5): Stromröhre über die Stromfunktion (`BADE/StreamTube.lean`)

Befund zum zylindrischen Kontrollvolumen: Für den Impuls trägt der Weg über Rechtecke nicht. Der Axialimpulsfluss r (u² + p) springt über die Schicht, und der Divergenzsatz von Mathlib verlangt auf dem ganzen Rechteck stetige Flüsse. Für die Masse gibt es einen Umweg, der nur den eindimensionalen Hauptsatz braucht: die Stokes-Stromfunktion.

Neue Annahme `IsStreamFunction F ψ ψe`: ψ stetig auf r ≥ 0 (auch über Schicht und Scheibe), ∂ψ/∂r = r u und ∂ψ/∂x = −r v im Strömungsgebiet, ψ = 0 auf der Achse, ψ = ψe auf der Schicht. Die Existenz von ψ ist nicht bewiesen.

Bewiesen (kein `sorry`):

- `IsStreamFunction.flux_eq`: ∫ r u dr über ein radiales Segment ist die Differenz von ψ an den Enden, auch wenn das Segment die Schicht in abzählbar vielen Punkten trifft.
- `IsStreamFunction.tube_flux`, `tube_flux_eq`: Durch jeden Querschnitt der Stromröhre (Achse bis Schichtpunkt) geht derselbe Fluss ψe. Das ist die Massenbilanz der Stromröhre.
- `IsStreamFunction.psi_edge`, `disc_flux`: ψ = ψe in der Kante; der Fluss durch die Schnitte x → 0⁻, 0 ≤ r ≤ 1 strebt gegen ψe. Die mittlere Axialgeschwindigkeit durch die Scheibe ist also u_d = 2ψe.
- `psi_e_far_wake`: Wird der Nachlauf ein Parallelstrahl (u → u_w gleichmäßig auf Querschnitten mit Radius → r_w), so ist ψe = u_w r_w²/2. Das ist hC: u_d = u_w r_w².
- `wake_speed_of_head`: Ist der Gesamtdruck im Nachlauf 1/2 − 4/9 (T1) und p → 0, v → 0, u → u_w ≥ 0, so ist u_w = 1/3. Das ist hB.
- `betz_far_wake_of_flow`: Aus diesen beiden und hM folgt r_w = √2, u_d = 2/3.

Von den drei Bilanzen aus `MomentumTheory.lean` ist damit nur noch hM (4/9 = u_d (1 − u_w)) Voraussetzung. hM braucht ein Kontrollvolumen, das Scheibe und Schicht enthält, und das Abklingen des Drucks fern der Scheibe.

Weiter vorausgesetzt: Existenz der Stromfunktion; Parallelstrahl-Verhalten des Fernnachlaufs; für hB der Gesamtdruck 1/2 − 4/9 im Nachlauf (in T1 bis auf die Stromlinien-Topologie bewiesen).

## Nachtrag 30.11.2026 (6): T6 – die Spirale ist der einzige selbstähnliche Kantenzustand (`BADE/SelfSimilar.lean`)

Entscheidung vom 30.11.2026: hM (Froude, 4/9 = u_d (1 − u_w)) bleibt benannte Voraussetzung; der Divergenzsatz für Gebiete mit der Schicht als Rand wird nicht formalisiert.

Bisher (`PowerLawUniqueness.lean`) war die Eindeutigkeit nur innerhalb der Potenzansätze q̄ = C ζ^(−a+iβ) gezeigt. Jetzt wird die Potenzform nicht mehr angenommen, sondern aus der Selbstähnlichkeit hergeleitet. Kein `sorry`.

Rahmen (Log-Koordinate L = ln ζ um die Kante): Schicht = logarithmische Spirale θ = s ln ρ, also die Gerade L = (1 + i s) ξ; Fluid = offener Streifen zwischen dieser Geraden und ihrer Verschiebung um 2πi. Die konjugierte Geschwindigkeit f ist im Streifen holomorph und bis auf beide Schichtseiten stetig. Selbstähnlich heißt: f(L + t (1 + i s)) = e^(μ t) f(L) mit einem komplexen μ, d. h. eine Drehstreckung um die Kante, die die Schicht in sich überführt, bildet die Strömung auf ein Vielfaches ihrer selbst ab.

- `selfSimilar_eq_powerLaw`: Eine holomorphe Funktion auf einem zusammenhängenden offenen Gebiet mit f(L + t d) = e^(μ t) f(L) ist ein Potenzgesetz C e^((μ/d) L).
- `selfSimilar_strip_eq_powerLaw`: dasselbe auf dem abgeschlossenen Spiralstreifen, einschließlich beider Schichtseiten.
- `selfSimilar_unique`: Ist eine selbstähnliche Strömung auf beiden Seiten tangential zur Schicht und trägt sie einen konstanten Bernoulli-Sprung λ² > 0, so ist s = −1 und f = C ζ^(−1/2 + i/2): die Schmidt–Sparenberg-Spirale.

Offener Kern von T6: dass der Kantenzustand der globalen Strömung überhaupt selbstähnlich ist, also dass eine beschränkte Lösung des lokalen Problems asymptotisch invariant unter Drehstreckungen wird. Das ist die Stelle, an der eine Monotonieformel (Weiss) oder ein gleichwertiges Argument gebraucht wird. Außerdem ist die Schicht hier von vornherein als logarithmische Spirale angesetzt.

## Nachtrag 30.11.2026 (7): T6 – Starrheit der logarithmisch-spiraligen Schicht (`BADE/SpiralRigidity.lean`, `BADE/StripLemmas.lean`)

Geplant war nur der Fall diskreter Selbstähnlichkeit. Herausgekommen ist mehr: Die Selbstähnlichkeit wird gar nicht gebraucht. Kein `sorry`.

**`spiral_rigidity`.** Die Schicht sei eine logarithmische Spirale θ = s ln ρ mit s ≠ 0. Die konjugierte Geschwindigkeit f (in der Log-Koordinate L = ln ζ) sei zwischen den beiden Schichtseiten holomorph und bis auf die Schicht stetig. Ist die Strömung auf beiden Seiten tangential zur Schicht und unterscheiden sich die Geschwindigkeitsquadrate der beiden Seiten um die Konstante λ² > 0, so ist s = −1 und f = C ζ^(−1/2 + i/2), also die Schmidt–Sparenberg-Spirale. Vorausgesetzt wird weder Selbstähnlichkeit (kontinuierlich oder diskret) noch eine Schranke oder Wachstumsbedingung für die Geschwindigkeit.

`ssVel_satisfies_rigidity_hypotheses`: die Voraussetzungen sind erfüllbar (die Schmidt–Sparenberg-Strömung erfüllt sie).

Beweisidee. In der Koordinate z = L/(1 + i s) ist das Fluid der Streifen 0 < Im z < h, h = 2π/(1 + s²), und W = dw/dz ist auf beiden Randgeraden reell. Die Bernoulli-Bedingung lautet W(x)² − W(x + b)² = c e^(2x), b = a + i h. Mit der gespiegelten Funktion R(z) = conj W(conj z + b) wird daraus eine Identität holomorpher Funktionen auf der reellen Achse, die dann im ganzen Streifen gilt (`bernoulli_in_strip`). Auf der oberen Geraden erzwingt sie sin 2h = 0. P = W² − A e^(2z) erfüllt P(z) = conj P(conj z + b), ist also 2a-periodisch und auf beiden Geraden reell, damit eine reelle Konstante p. Die Positivität von W² auf den beiden Geraden gibt A > 0, h = π (s² = 1) und a < 0 (s = −1); eine Nullstelle von A e^(2z) + p im Streifen gibt p = 0. Also W = K e^z.

Hilfssätze in `StripLemmas.lean`:

- `eq_zero_of_zero_on_bottom` (Randeindeutigkeit): holomorph in 0 < Im z < h, stetig bis zur reellen Achse und dort null ⇒ identisch null. Beweis über Verkleben mit 0, Cauchy–Goursat auf Rechtecken und den Satz von Morera aus Mathlib.
- `periodic_real_boundary_const`: holomorph im Streifen, stetig auf dem Abschluss, reell-periodisch und auf beiden Randgeraden reell ⇒ reelle Konstante. Beweis über Phragmén–Lindelöf für exp(± i P).

Einschränkungen. Die Schicht ist exakt als logarithmische Spirale vorausgesetzt (bis in die Kante und bis ins Unendliche, also das skalenfreie lokale Problem). Die Tangentialbedingung und der konstante Sprung gelten exakt auf der ganzen Schicht. Der Satz sagt nichts über Schichten anderer Form und nichts darüber, ob die globale Strömung an der Kante gegen dieses lokale Problem konvergiert. Er ersetzt `selfSimilar_unique` (Nachtrag 6), das als Spezialfall stehen bleibt.

Offener Kern von T6 damit: (i) die Schicht der globalen Strömung ist nahe der Kante asymptotisch eine logarithmische Spirale; (ii) der Übergang von der globalen Strömung zum skalenfreien lokalen Problem (Blow-up).

## Nachtrag 30.11.2026 (8): T6 – keine neutralen Moden (`BADE/NeutralModes.lean`, `Notizen/`)

Frage: Ist die logarithmische Spirale als Schichtform erzwungen? Papierrechnung in `Notizen/Kantenmoden-Papierrechnung.md`: lokal an einem Bogen nein; rund um die Kante linearisiert ja; nichtlinear offen.

- `no_neutral_modes` (kein `sorry`): Das um den Schmidt–Sparenberg-Zustand linearisierte Kantenproblem hat für reelle Frequenz k ≠ 0 nur die triviale Lösung. Es gibt also keine beschränkten, log-periodischen Störmoden; der Zustand ist linear isoliert.
- `two_add_sq_le_exp_add_exp_neg`: e^x + e^(−x) ≥ 2 + x².

Formalisiert ist das lineare 2×2-System und seine eindeutige Lösbarkeit. **Nicht formalisiert** ist die Herleitung dieses Systems aus dem nichtlinearen Problem. Sie ist eine Handrechnung, numerisch gegen die nichtlinearen Bedingungen kontrolliert (`Notizen/check_linearisation.py`: Residuen ∝ ε² für die Eigenmoden, ∝ ε für alles andere).

Nebenergebnis (numerisch, nicht formalisiert): Exponenten der Annäherung an den Spiralzustand zur Kante hin, κ₁ = 0,7867 ± 1,0536 i, κ₂ = 1,8238 ± 2,0911 i, …; Abweichung ∝ ρ^0,787 cos(1,054 ln ρ + Phase).

## Gesamtaufstellung (Stand 30.11.2026 abends)

| Teil | Aussage | In Lean formalisiert | Bewiesen? |
|---|---|---|---|
| T0 | Bernoulli aus Euler (differentiell) | `FlowParts.lean` | ja |
| T1 | Sprung 8/9 der Geschwindigkeitsquadrate auf der Schicht | `Bernoulli.lean`, `Topology.lean` | ja, für wirbelfreie Strömung und unter zwei reinen Lagevoraussetzungen über die Schicht (Nachtrag 9) |
| T2 | 4/(9M) ≤ γ ≤ 2M bei Geschwindigkeiten ≤ M | `FlowParts.lean`, `Bernoulli.lean` | ja (Sprung aus T1) |
| T3 | Spirale ist exakte lokale Lösung, beschränkt, voller Sprung | `SchmidtSparenberg.lean`, `Betz.lean` | ja |
| T4 | Spiralgeschwindigkeit hat an der Kante keinen Grenzwert | `FlowParts.lean` | ja |
| T5 | voller Sprung und einseitige Grenzwerte von ∇Ψ unvereinbar | `EdgeC1.lean`; Kette zu Theorem 4: `Theorem4.lean`, `ConeReduction.lean`, `EdgeBlowUp.lean`, `ACFFunctional.lean`, `BlowUpExistence.lean` | `EdgeC1`: ja, unter der Voraussetzung über den passiven Zweig; Theorem-4-Kette: bedingt (`EdgeConeHypothesis`) |
| T6 | Kante der globalen Strömung im Spiralzustand (BADE 2) | `PowerLawUniqueness.lean`, `SelfSimilar.lean`, `SpiralRigidity.lean`, `StripLemmas.lean`, `NeutralModes.lean` | teilweise: Eindeutigkeit bei exakt logarithmisch-spiraliger Schicht ja; keine neutralen Moden des linearisierten Systems ja; Schichtform nichtlinear und Übergang global → lokal offen |
| T7 | Bilanzen der Stromröhre aus den Gleichungen | `Balances.lean`, `StreamTube.lean` | teilweise: Erhaltungsform, Rechteckbilanzen, hC und hB ja; hM (Froude) ist Voraussetzung; Existenz der Stromfunktion und Parallelstrahl sind Voraussetzungen |
| T8 | Fernnachlauf r_w = √2, u_w = 1/3, u_d = 2/3 | `MomentumTheory.lean`, `StreamTube.lean` | ja, aus den drei Bilanzen |
| T9 | Existenz der globalen Strömung (BADE 1) | nur als Aussage: `FlowDefs.lean`, `Statement.lean` | nein (`BADE_conjecture` mit `sorry`) |

Damit: T0, T2, T3, T4, T8 vollständig; T1, T5, T6, T7 teilweise oder bedingt; T9 offen. Das BADE-Theorem selbst ist nicht bewiesen.

## Nachtrag 01.12.2026 (9): T1 geschlossen, bedingtes BADE-Theorem (`BADE/Topology.lean`, `BADE/Conditional.lean`)

### T1 (`Topology.lean`, kein `sorry`)

Die „Stromlinien-Topologie“ wird nicht mehr gebraucht. Neue Annahme: die Strömung ist im Strömungsgebiet wirbelfrei, ∂v/∂x = ∂u/∂r (`Irrotational`; alle Wirbelstärke sitzt auf der Schicht).

- `IsBetzFlow.fderiv_head_eq_zero` (Crocco): in einer wirbelfreien Betz-Strömung verschwindet der Gradient des Gesamtdrucks.
- `IsBetzFlow.head_eq_of_mem_component`: H ist auf jeder Zusammenhangskomponente des Strömungsgebiets konstant.
- `IsBetzFlow.head_eq_half_of_reachesUpstream`: H = 1/2 in jedem Punkt, dessen Komponente beliebig weit stromauf reicht (`ReachesUpstream`).
- `IsBetzFlow.head_of_behindDisc`: H = 1/2 − 4/9 in jedem Punkt, dessen Komponente die Rückseite der Scheibe berührt (`BehindDisc`).
- `IsBetzFlow.sheet_jump_betz_of_position`: liegen die Punkte neben der +-Seite der Schicht in der stromauf reichenden Komponente und die neben der −-Seite hinter der Scheibe, so ist |v⁺|² − |v⁻|² = 8/9.

Übrig bleiben zwei Voraussetzungen, die nur die Lage der Schicht in der Ebene betreffen (welche Seite der Kurve womit zusammenhängt). Sie für eine gegebene Schicht zu beweisen ist ein Argument vom Typ Jordanscher Kurvensatz; Strömungsmechanik steckt nicht mehr darin.

### Bedingtes BADE-Theorem (`Conditional.lean`, kein `sorry`)

`BADEHypotheses F ψ ψe uw rw M δ` listet alles, was nicht bewiesen ist:

1. `betz`: es gibt eine Betz-Strömung (T9, der Kern);
2. `irrotational`: sie ist außerhalb der Schicht wirbelfrei;
3. `outer_side`, `wake_side`: Lage der Schicht;
4. `sheet_speed`, `edge_speed`: Geschwindigkeit auf der Schicht und nahe der Kante durch M beschränkt (Geschwindigkeitsteil von BADE 3);
5. `stream`: Stokes-Stromfunktion;
6. `far_wake`: Parallelstrahl im Fernnachlauf;
7. `froude`: Axialimpulsbilanz 4/9 = u_d (1 − u_w).

`BADE_conditional`: Unter `BADEHypotheses` gelten der Sprung 8/9 auf der ganzen Schicht, 4/(9M) ≤ γ ≤ 2M, BADE 1 (`BoundedStrength`), BADE 3 (`BoundedAtEdge`), u_w = 1/3, u_d = 2ψe = 2/3, r_w = √2 und BADE 4 (`WakeRadiusSqrtTwo`, `FiniteWakeRadius`).

`BADE_of_hypotheses`, `BADE_reduction`: Die Aussage der Vermutung (`Statement.lean`) folgt, wenn es eine Strömung mit `BADEHypotheses` gibt, deren Schicht an der Kante eine Schmidt–Sparenberg-Spirale ist (BADE 2, achte Voraussetzung).

Nicht bewiesen ist, dass die Voraussetzungen zusammen erfüllbar sind; das wäre gerade die Existenz der Strömung. BADE 2 für die globale Strömung ist Voraussetzung, keine Folgerung: Die Sätze zum lokalen Kantenproblem (`SpiralRigidity.lean`, `NeutralModes.lean`, `EdgeC1.lean`) stützen sie, sind aber durch keinen bewiesenen Satz mit F verbunden.

### Build-Prüfung auf dem Notebook

`build-pruefen.bat` im Projektordner holt den Mathlib-Cache, baut das Projekt und schreibt das Ergebnis nach `build-log.txt`.

## Nachtrag 01.12.2026 (10): `Irrotational` ist Feld von `IsBetzFlow`; Build auf dem Notebook geprüft

- `Irrotational` steht jetzt in `FlowDefs.lean`; `IsBetzFlow` hat das neue Feld `irrotational`. Die Sätze in `Topology.lean` brauchen kein eigenes Argument `hirr` mehr, und `BADEHypotheses` hat ein Feld weniger. Die Liste aus Nachtrag 9 lautet damit: 1. `betz` (einschließlich Wirbelfreiheit), 2. `outer_side`, `wake_side`, 3. `sheet_speed`, `edge_speed`, 4. `stream`, 5. `far_wake`, 6. `froude`; dazu BADE 2 als siebte Voraussetzung von `BADE_of_hypotheses`.
- Die Aussagen von `BADE_conditional`, `BADE_of_hypotheses`, `BADE_reduction` sind unverändert.
- Build auf dem Windows-Notebook (Lean 4.35.0) am 01.12.2026 mit `build-pruefen.bat` geprüft: 21 Module, Gesamt-Build und `Axioms.lean` ohne Fehler, 73 Einträge nur mit `propext`, `Classical.choice`, `Quot.sound`. Hinweis: ein paralleles `lake build` direkt nach dem Entpacken des Mathlib-Caches brach dort mit Lesefehlern auf `.olean`-Dateien ab; das Skript baut deshalb Modul für Modul.

### Stand T1 bis T10 am 01.12.2026 (T1 bis T10 = T0 bis T9 der Projektzählung)

| Nr. | Inhalt | Stand | Dateien | Was fehlt |
|---|---|---|---|---|
| T1 (T0) | Bernoulli aus Euler; H = 1/2 stromauf, Abfall 4/9 an der Scheibe | bewiesen | `Bernoulli.lean`, `Topology.lean` | nichts |
| T2 (T1) | Sprung \|v⁺\|² − \|v⁻\|² = 8/9 auf der Schicht | bewiesen bis auf zwei Lage-Voraussetzungen | `Topology.lean` | `outer_side`, `wake_side` (Jordan-Kurven-Argument) |
| T3 (T2) | 4/(9M) ≤ γ ≤ 2M | bewiesen, bedingt durch Geschwindigkeitsschranke M | `FlowParts.lean`, `Bernoulli.lean` | Schranke M selbst (Teil von BADE 3) |
| T4 (T3) | Schmidt–Sparenberg-Spirale ist exakte lokale Lösung | bewiesen | `SchmidtSparenberg.lean`, `PowerLawUniqueness.lean` | nichts |
| T5 (T4) | Spiralgeschwindigkeit beschränkt, ohne Grenzwert an der Kante | bewiesen | `FlowParts.lean` | nichts |
| T6 (T5) | keine einseitigen Gradienten-Grenzwerte an der Kante | bewiesen (`EdgeC1.lean`); Theorem-4-Kette bedingt | `EdgeC1.lean`, `Theorem4.lean`, `ConeReduction.lean`, `EdgeBlowUp.lean`, `BlowUpExistence.lean` | `EdgeConeHypothesis` |
| T7 (T6) | Kante der globalen Strömung ist im Spiralzustand (BADE 2) | lokal: Starrheit der Spirale, keine neutralen Moden; global offen | `SelfSimilar.lean`, `StripLemmas.lean`, `SpiralRigidity.lean`, `NeutralModes.lean` | Übergang global → lokal; Herleitung des linearen Problems; nichtlineare Schichtform |
| T8 (T7) | Stromröhren-Bilanzen | Masse und Energie hergeleitet; Impuls angenommen | `Balances.lean`, `StreamTube.lean` | `froude` (Axialimpulsbilanz), Existenz der Stromfunktion |
| T9 (T8) | Fernnachlauf u_w = 1/3, u_d = 2/3, r_w = √2 | bewiesen aus den Bilanzen | `MomentumTheory.lean`, `StreamTube.lean`, `Conditional.lean` | Parallelstrahl-Annahme `far_wake` |
| T10 (T9) | Existenz der globalen Strömung | offen | `FlowDefs.lean`, `Statement.lean` (ein `sorry`) | alles; offenes Forschungsproblem |

Zusammenfassung: `BADE_conditional` fasst T1 bis T3, T8 und T9 zu einem Satz über eine gegebene Strömung zusammen. Das BADE-Theorem selbst ist nicht bewiesen; es fehlen T10 und der globale Teil von T7.

## Nachtrag 01.12.2026 (11): Die globale Strömung von der Kante aus gesehen (`BADE/EdgeScaling.lean`, kein `sorry`)

Zwei Brücken zwischen der globalen Strömung F und dem lokalen Kantenproblem; erster Schritt zum globalen Teil von T7 (Projektzählung T6).

### A. Sprungbedingung für die Stromfunktion

- `IsStreamFunction.psiGradSq_eq`: im Strömungsgebiet ist |∇ψ|² = r² (u² + v²).
- `sheet_jump_psi`: unter den Voraussetzungen von `sheet_jump_betz_of_position` hat |∇ψ|² auf der Schicht einseitige Grenzwerte mit |∇ψ⁺|² − |∇ψ⁻|² = (8/9) r².
- `jump_coefficient_tendsto`: (8/9) r² → 8/9 an der Kante.

Das ist die freie Randbedingung des Funktionals aus Gl. (11) des BoCoScha-Papers mit λ_E² = 8/9, jetzt für die globale Strömung hergeleitet.

### B. Die reskalierte Strömung X ↦ g(E + ρX) (`resc`)

- `resc_curl`: die reskalierte Geschwindigkeit ist auf jeder Skala exakt wirbelfrei.
- `resc_div`, `resc_div_bound`: ihre ebene Divergenz ist −ρ v/r, also betragsmäßig ≤ 2Mρ, wo die Geschwindigkeit ≤ M und r ≥ 1/2 ist.
- `blowup_limit_planar`: Konvergieren längs ρ_n → 0 die Ableitungen der reskalierten Geschwindigkeit in einem Punkt gegen die von (U₀, V₀), so gilt dort ∂U₀/∂X + ∂V₀/∂Y = 0 und ∂V₀/∂X = ∂U₀/∂Y. Der Grenzwert ist eine ebene Potentialströmung; der achsensymmetrische Term ist verschwunden.

Damit ist das ebene Kantenproblem aus `SpiralRigidity.lean` als Grenzproblem der globalen Strömung identifiziert (Geschwindigkeitsschranke und Sprung 8/9 sind skaleninvariant).

Nicht bewiesen (Rest von T7): dass die reskalierten Strömungen überhaupt konvergieren (Kompaktheit; braucht in ρ gleichmäßige Schranken für den reskalierten Geschwindigkeitsgradienten); dass die Schicht eines Grenzwerts eine logarithmische Spirale θ = s ln ρ ist (erst dann greift `spiral_rigidity` und liefert s = −1); dass der Grenzwert bis auf die zur Streckung gehörende Drehung nicht von der Folge abhängt.

## Nachtrag 03.12.2026 (12): Zusatzsatz `BadeCp` – Leistungsbeiwert bei gleichförmiger Last (`BADE/PowerCoefficient.lean`, kein `sorry`), Version 0.2.0

Bei gleichförmigem Drucksprung b ist c_P = 4 b ψ_e, mit ψ_e = Wert der Stromfunktion auf der Wirbelschicht (Durchfluss durch die Scheibe / 2π).

- `cPSection`: c_P auf dem Schnitt x = const < 0, definiert als 4 ∫₀¹ Δp(r) · r u(x, r) dr.
- `cPSection_uniform`: bei Δp = b ist das 4 b ∫₀¹ r u dr.
- `cP_uniform`: für x → 0⁻ strebt es gegen 4 b ψ_e (aus `IsStreamFunction.disc_flux`).
- `cP_indep_of_sheet`: zwei Strömungen mit gleichem ψ_e haben gleiches c_P, unabhängig von Form und Lage ihrer Schichten.
- `cP_betz`, `cP_betz_value`: b = 4/9 gibt (16/9) ψ_e, mit 2ψ_e = 2/3 also 16/27.
- `BadeCp`, `BadeCp_betz`: beides als ein Satz; `DiscSectionsRegular` fasst die Regularitätsvoraussetzung an die Schnitte zusammen.

Nicht gesagt: ψ_e selbst hängt von der ganzen Strömung ab; die Leistung ist als ∫ Δp · u dA definiert, nicht aus einer Energiebilanz hergeleitet.

Stand: 24 Module, 84 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 03.12.2026 ohne Fehler gelaufen.

## Nachtrag 04.12.2026 (13): Das adiabatische Gesetz der langsam drehenden Spirale (`BADE/Adiabatic.lean`, kein `sorry`; `BADE/AdiabaticStatement.lean`, zwei Vermutungen) – v0.3.0

Bezug: Notiz `BetzVortexSheet`, Abschnitt „The slowly turning spiral: the adiabatic law“: dB/d ln ρ = −2B³ [1 + O(B²)], M = ½ coth(2πB) [1 + O(B²)].

### Bewiesen (`Adiabatic.lean`)

- `adiabatic_integral`, `adiabatic_solution`: aus B′ = −2B³ folgt 1/B² = 4(ξ − ξ_s), also B = [4 ln(ρ/ρ_s)]^(−1/2).
- `coth_law_product`: M = ½ coth(2πB) ist die Beziehung V_out V_in sinh(2πB) = −b.
- `tanhRate_leading`: das tanh-Gesetz B′ = −(B²/π) tanh(2πB) hat den führenden Term −2B³.
- Formel erster Ordnung (Klammer h + B′K mit h = 1/(1 − e^(−2πκ)), κ = 2B/(1 − iB)): `hasDerivAt_adH`, `hasDerivAt_adH'` (die verwendeten h′, h″ sind die Ableitungen von h); `adiabatic_first_order`: die aus der Tangentialbedingung folgende Rate erfüllt B′/B³ → −2 für B → 0⁺; `adiabatic_first_order_M`: M/(½ coth(2πB)) → 1.

### Vermutungen (`AdiabaticStatement.lean`, nicht in der Bibliothek)

- `adiabatic_inner_conjecture` (Grenzwertform): für eine Lösung des ebenen inneren Problems mit B → 0 im Fernfeld gilt B′/B³ → −2.
- `adiabatic_betz_conjecture` (Bereichsform): es gibt 0 < c₁ < c₂, so dass die Betz-Schicht für c₁ < ρ < c₂ eine Spirale mit B > 0 und |B′/B³ + 2| ≤ 12 B² ist. Die 12 ist die aufgerundete Korrektur c ≈ 11,5 der Formel erster Ordnung.

### Nicht bewiesen

Die Herleitung der Formel erster Ordnung aus der Plemelj-Darstellung (Mehrskalenentwicklung ohne Fehlerschranke) und die Korrekturkonstante c selbst.

Stand: 25 Module, 92 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 04.12.2026 ohne Fehler gelaufen.

## Nachtrag 09.12.2026 (14): Blow-up-Grenzwerte der globalen Stromfunktion an der Kante (`BADE/GlobalBlowUp.lean`, kein `sorry`)

Erster Punkt aus „Rest von T7“ (Nachtrag 11): Kompaktheit der Reskalierungen, auf der Ebene der Stromfunktion.

Neue benannte Voraussetzung `SheetMeetsLinesCountably`: die Schicht schneidet jede Gerade x = const und jede Gerade r = const nur in abzählbar vielen Punkten (für eine logarithmische Spirale erfüllt, ebenso für jede analytische Kurve ohne geraden Abschnitt).

- `abs_sub_le_of_deriv_off_countable`: Mittelwertabschätzung |f(b) − f(a)| ≤ K (b − a), wenn die Ableitung außerhalb einer abzählbaren Menge existiert und durch K beschränkt ist (in Mathlib gibt es das nur ohne Ausnahmemenge).
- `psi_lipschitz_box`: ist die Geschwindigkeit im Abstand δ von der Kante durch M beschränkt (`edge_speed`), so gilt auf dem Quadrat mit halber Seite d ≤ min(δ/2, 1/2) um die Kante |ψ(q) − ψ(p)| ≤ (1 + d) M (|Δx| + |Δr|). Die Geschwindigkeit darf an Schicht und Scheibe springen; gebraucht wird nur die Stetigkeit von ψ aus `IsStreamFunction`.
- `psi_edge`: ψ = ψ_e an der Kante.
- `psiC_lipschitzOnWith`: dasselbe in komplexer Schreibweise z = x + i r, Konstante √2 (1 + d) M.
- `global_blowUp_exists`, `BADEHypotheses.blowUp_exists`: zu jeder Folge ρₙ → 0⁺ gibt es eine Teilfolge und eine Lipschitz-Funktion Ψ₀ der Ebene mit Ψ₀(0) = 0, so dass (ψ(E + ρX) − ψ_e)/ρ längs der Teilfolge in jedem Punkt X gegen Ψ₀(X) konvergiert.

Damit ist die globale Strömung zum ersten Mal durch einen bewiesenen Satz mit einem ebenen Grenzobjekt an der Kante verbunden.

Nicht bewiesen: dass Ψ₀ außerhalb einer Grenzschicht harmonisch ist; dass Ψ₀ die Sprungbedingung |∇Ψ₀⁺|² − |∇Ψ₀⁻|² = 8/9 erfüllt (dafür braucht man Nichtentartung von ψ an der Schicht, der eigentlich schwere Schritt); dass die Nullmenge von Ψ₀ eine logarithmische Spirale ist (erst dann greift `spiral_rigidity`); dass Ψ₀ nicht von der Teilfolge abhängt.

Stand: 26 Module, 98 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Gebaut in der Cloud mit Lean 4.35.0 und Mathlib v4.35.0 (aus den Quellen). Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 09.12.2026 ohne Fehler gelaufen.

## Nachtrag 09.12.2026 (15): Die Gleichung des Blow-up-Grenzwerts (`BADE/BlowUpEquation.lean`, kein `sorry`)

Zweiter Punkt aus „Rest von T7“. Im Strömungsgebiet gilt für die Stokes-Stromfunktion Δψ = ψ_r / r = u (Stokes-Operator und Wirbelfreiheit, `rescA_add_rescB`). Für die reskalierten Funktionen Ψₙ(X) = (ψ(E + ρₙX) − ψ_e)/ρₙ folgt ΔΨₙ = ρₙ u(E + ρₙX), und das geht gegen null, weil |u| ≤ M nahe der Kante.

- `line_parts`: zweimalige partielle Integration auf einer Geraden, ∫ f g″ = ∫ f″ g; f muss nur auf einer offenen Menge um den Träger von g zweimal differenzierbar sein.
- `weak_parts_x`, `weak_parts_r`: dasselbe in der Ebene, je Koordinate (Fubini).
- `rescPsi_weak_identity`: ∫ Ψₙ Δφ = ρₙ ∫ u(E + ρₙX) φ(X) dX für C²-Testfunktionen φ, deren Träger dort liegt, wo E + ρₙX im Strömungsgebiet ist.
- `weak_limit`: dominierte Konvergenz für ∫ Ψₙ Δφ.
- `blowUp_limit_weakHarmonic`, `blowUp_exists_weakHarmonic`: ein Blow-up-Grenzwert Ψ₀ erfüllt ∫ Ψ₀ Δφ = 0 für jede C²-Testfunktion φ mit kompaktem Träger in einer offenen Menge U, die von den reskalierten Schichten und der reskalierten Scheibe schließlich gemieden wird. Ψ₀ ist also abseits der Grenzschicht schwach harmonisch.

Nicht bewiesen: das Weylsche Lemma (stetig und schwach harmonisch ⇒ harmonisch; klassisch, aber nicht in Mathlib v4.35.0); die Sprungbedingung 8/9 für Ψ₀ an der Grenzschicht (der eigentlich schwere Schritt, braucht Nichtentartung von ψ an der Schicht); dass die Grenzschicht eine logarithmische Spirale ist; Unabhängigkeit von der Teilfolge.

Stand: 27 Module, 106 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Gebaut in der Cloud mit Lean 4.35.0 und Mathlib v4.35.0. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 09.12.2026 ohne Fehler gelaufen.

## Nachtrag 09.12.2026 (16): Die Nullmenge des Blow-up-Grenzwerts enthält eine logarithmische Spirale (`BADE/BlowUpSpiral.lean`, kein `sorry`)

Dritter Punkt aus „Rest von T7“. BADE 2 (`SchmidtSparenbergEdge`) ist hier Voraussetzung, nicht Folgerung.

- `blowUp_zero_of_approx`: Ψ₀ = 0 in jedem Punkt, der von Punkten der reskalierten Schichten approximiert wird (die reskalierten Stromfunktionen sind gleichmäßig Lipschitz und verschwinden auf der Schicht).
- `exists_sheet_at_distance`: zu jedem kleinen Abstand ℓ gibt es einen Schichtpunkt mit kleinem Parameter und Abstand genau ℓ von der Kante (Zwischenwertsatz).
- `blowUp_zero_on_spiral`: ist die Schicht an der Kante eine Schmidt–Sparenberg-Spirale (θ + σ ln ρ → c) und konvergiert die Phase σ ln ρₙ mod 2π gegen β, so verschwindet Ψ₀ auf der Spirale r ↦ r (cos(c − β − σ ln r), sin(c − β − σ ln r)).
- `exists_phase_subseq`: eine Teilfolge mit konvergenter Phase gibt es immer.
- `blowUp_spiral_exists`: alles zusammen: Existenz von Ψ₀ längs einer Teilfolge, schwach harmonisch auf von den reskalierten Schichten gemiedenen offenen Mengen, Nullstellen auf einer logarithmischen Spirale der Steigung eins.

Damit ist BADE 2 mit dem ebenen Grenzproblem verbunden. Nicht bewiesen: BADE 2 selbst; die Sprungbedingung 8/9 für Ψ₀ an der Spirale; dass Ψ₀ nur auf der Spirale verschwindet; schwache Harmonizität auf dem ganzen Komplement der Spirale (die Voraussetzung über gemiedene offene Mengen folgt hier nicht aus BADE 2, weil die Schicht für große Parameter in die Nähe der Kante zurückkehren könnte).

Stand: 28 Module, 111 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Gebaut in der Cloud mit Lean 4.35.0 und Mathlib v4.35.0. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 09.12.2026 ohne Fehler gelaufen.

## Nachtrag 09.12.2026 (17): Der Sprung 8/9 an der Grenzspirale (`BADE/BlowUpJump.lean`, kein `sorry`; `BADE/JumpStatement.lean`, eine Vermutung)

Vierter Punkt aus „Rest von T7“.

### Bewiesen (`BlowUpJump.lean`)

- `psiGradSq_rescPsi`: die Reskalierung (ψ(E + ρX) − ψ_e)/ρ erhält Gradienten, |∇Ψ_ρ|²(X) = |∇ψ|²(E + ρX).
- `rescaled_sheet_jump`: auf jeder Skala ρ und in jedem reskalierten Schichtpunkt existieren die einseitigen Grenzwerte von |∇Ψ_ρ|² längs der Normalen und unterscheiden sich um (8/9) r² (r = Abstand des Schichtpunkts von der Achse). Voraussetzung sind die beiden Lage-Voraussetzungen aus `sheet_jump_psi`.
- `blowUp_jump_of_convergence`: konvergieren reskalierte Schichtpunkte gegen X₀ und die einseitigen Werte von |∇Ψₙ|² dort gegen G⁺, G⁻, so ist G⁺ − G⁻ = 8/9 (weil r → 1).

### Vermutung (`JumpStatement.lean`, nicht in der Bibliothek)

- `blowUp_jump_conjecture`: längs einer Teilfolge verschwindet der Grenzwert Ψ₀ auf einer logarithmischen Spirale, und die einseitigen Grenzwerte von |∇Ψ₀|² quer zur Spirale unterscheiden sich betragsmäßig um 8/9.

### Was fehlt

Die Konvergenz der einseitigen Gradienten (Voraussetzung von `blowUp_jump_of_convergence`). Sie folgte aus Nichtentartung von ψ an der Schicht und C¹-Konvergenz bis an die Schicht von beiden Seiten; das ist der schwere Schritt der Regularitätstheorie freier Ränder und hier offen. Hier wären Methoden aus der Theorie freier Ränder (etwa nach Weiss) gefragt.

Stand: 29 Module, 114 Einträge in `Axioms.lean`, nur die drei Standardaxiome; `JumpStatement.lean` meldet die vorgesehene `sorry`-Warnung. Gebaut in der Cloud mit Lean 4.35.0 und Mathlib v4.35.0; der Build auf dem Notebook steht noch aus.

## Nachtrag 09.12.2026 (18): Reduktionssatz (`BADE/Reduction.lean`, kein `sorry`; Übersicht `REDUCTION.md`)

Die BADE-Vermutung wird auf vier offene Aussagen zurückgeführt, die als `Prop` ausgeschrieben sind:

- `BetzCore F ψ ψe uw rw`: was ein Existenzsatz liefern muss (Betz-Strömung, Stromfunktion, Lage der beiden Schichtseiten, Fernnachlauf als Parallelstrahl).
- L1 `OpenExistence`: es gibt eine Strömung mit `BetzCore` (T9).
- L2 `OpenLipschitz`: jede solche Strömung hat beschränkte Geschwindigkeit auf der Schicht und nahe der Kante.
- L3 `OpenFroude`: jede solche Strömung erfüllt die Impulsbilanz 4/9 = u_d (1 − u_w).
- L4 `OpenEdge`: jede solche Strömung mit L2 ist an der Kante im Spiralzustand (BADE 2).

Bewiesen: `BADE_of_open_statements` (L1 ∧ L2 ∧ L3 ∧ L4 ⇒ BADE, dazu Sprung 8/9, u_w = 1/3, u_d = 2/3, r_w = √2) und `BADE_conjecture_of_open_statements` (genau die Aussage von `Statement.lean`). Der Satz ist eine Umordnung von `BADE_reduction` (Nachtrag 9): die Voraussetzungen sind jetzt in Existenz (L1) und drei Aussagen „für jede Lösung“ (L2–L4) getrennt, so wie sie in der Theorie freier Ränder behandelt würden.

`REDUCTION.md` fasst das Problem, die vier Aussagen, den Stand zu L4 und drei Fragen an einen Fachmann für freie Ränder auf einer Seite zusammen (Englisch).

Stand: 30 Module, 117 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Gebaut in der Cloud; der Build auf dem Notebook (zusammen mit Nachtrag 17) steht noch aus.

## Nachtrag 12.12.2026 (19): Die Formel erster Ordnung aus der Plemelj-Darstellung (`BADE/AdiabaticPlemelj.lean`, kein `sorry`)

Bezug: Notiz `BetzVortexSheet`, Abschnitte „An integral representation“ (Plemelj-Darstellung q̄² = λ²/(2πi) ∫ conj(dt)/(t − ζ)) und „The slowly turning spiral“. Die Notiz gibt nur das Ergebnis der Entwicklung an; die Rechnung wurde rekonstruiert und vor der Formalisierung numerisch geprüft (B = 0,3: B′-Koeffizient aus dem Integral gleich K auf 10 Stellen).

Ansatz: die Schicht um einen Punkt ζ₀ quadratisch entwickelt, θ_s(ξ₀ + u) = θ_s − Bu − ½B′u², also t(u) = ζ₀ exp(au − iB′u²/2), a = 1 − iB. Der Integrationsweg wird auf v = au gedreht und auf die Gerade Im v = −π gelegt; dort konvergieren alle Integrale absolut, und die Konstante der Plemelj-Formel ist festgelegt.

### Bewiesen

- `plemelj_integrand_eq`: e^(2iϑ_s) conj(t′(u))/(t(u) − ζ₀) ist der Integrand P(u) = (a/ā) e^(āu + iB′u²/2)(ā + iB′u)/(e^φ(u) − 1).
- `plemelj_hasDerivAt`: Ableitung von P nach B′ bei B′ = 0 (der in B′ lineare Teil).
- `integral_exp_div_one_add_exp`: ∫ e^(sx)/(1 + e^x) dx = π/sin(πs) für 0 < Re s < 1 (logistische Substitution, Beta-Integral, Spiegelungsformel).
- `hasDerivAt_plJ`: die Momente ∫ v^n f_s sind die Ableitungen nach s (Differentiation unter dem Integral); `plJg_eq`: partielle Integration.
- `plemeljBase_eq`: Grundintegral = h(κ); `plemeljFirst_eq`: Integral des B′-Teils = K. Beides für 0 < B < 1.
- `adiabatic_from_plemelj`, `adiabatic_from_plemelj_M`: die aus der Tangentialbedingung dieser Integrale folgende Rate erfüllt B′/B³ → −2, und M/(½ coth 2πB) → 1.

Damit ist der in Nachtrag 13 als „nicht bewiesen“ geführte Schritt von der Plemelj-Darstellung zur Klammer h + B′K formalisiert, im Sinn der Stufen 2 und 3 der Übergabenotiz: Stufe 2 (eingefrorene Spirale, Cauchy-Integral über Beta-Integral und Spiegelungsformel) vollständig, Stufe 3 für die erste Ordnung in B′. Eine benannte Restannahme |Rest| ≤ C(B′² + |B″|) wird nicht formuliert.

### Nicht bewiesen

Dass die in der ersten Ordnung vernachlässigten Terme (B′², B″, die Schicht fern von ζ₀) klein sind (Mehrskalenentwicklung ohne Fehlerschranke, Stufe 4); dass die Drehung des Weges die richtige Regularisierung für die wirkliche Schicht ist; welche Seite der Schicht die Gerade Im v = −π liefert, ist nur numerisch geprüft (sie liefert h, die Gerade Im v = +π liefert h − 1). Die Vermutungen in `AdiabaticStatement.lean` bleiben unverändert.

Stand: 31 Module, 124 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 12.12.2026 ohne Fehler gelaufen (alle Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur an den vier vorgesehenen Stellen); damit ist auch der Notebook-Build der Nachträge 17 und 18 erledigt.

## Nachtrag 12.12.2026 (20): Weylsches Lemma und harmonische Blow-up-Grenzwerte (`BADE/Weyl.lean`, kein `sorry`)

Schließt die in Nachtrag 15 offen gelassene Lücke „stetig und schwach harmonisch ⇒ harmonisch“. Mathlib v4.35.0 enthält das Weylsche Lemma nicht; es ist hier für die Ebene bewiesen.

- `lap_comp_equivRealProd`, `integral_mul_laplacian_eq_zero`: Übertragung von ℝ × ℝ nach ℂ; der Koordinaten-Laplace `lap` ist dort der Laplace-Operator Δ von Mathlib.
- `laplacian_convolution`, `laplacian_mollify_eq_zero`: Glättung gₙ = g ⋆ φₙ; Δgₙ(x) = ∫ g(t) (Δφₙ)(x − t) dt, also Δgₙ = 0 überall dort, wo die Kugel vom Radius 1/(n+1) um x in der offenen Menge liegt.
- `poisson_of_weak`: die Poisson-Formel gilt für gₙ und geht mit n → ∞ auf g über (dominierte Konvergenz auf dem Kreis).
- `harmonicAt_of_poisson`: das Poisson-Integral einer stetigen Funktion ist Realteil einer analytischen Funktion, also harmonisch.
- `weyl_lemma`: ist U offen, f stetig und ∫ f Δφ = 0 für jede C²-Testfunktion φ mit kompaktem Träger in U, so ist f auf U harmonisch (`HarmonicOnNhd` aus Mathlib). `weyl_lemma_analyticAt`: f ist dann auf U reell-analytisch.
- `blowUp_limit_harmonic`, `blowUp_exists_harmonic`: ein Blow-up-Grenzwert Ψ₀ ist auf jeder offenen Menge U harmonisch, die von den reskalierten Schichten und der reskalierten Scheibe schließlich gemieden wird.

Vorausgesetzt ist die Stetigkeit von f auf der ganzen Ebene; für Ψ₀ (Lipschitz-stetig) reicht das. Nicht bewiesen: das Verhalten von Ψ₀ an der Grenzschicht selbst (Sprungbedingung 8/9); die Gestalt der Grenzschicht; welche offenen Mengen gemieden werden (das bleibt Voraussetzung an U).

Stand (nach Zusammenführung mit den Nachträgen 17 bis 19 auf `main`): 32 Module, 130 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 12.12.2026 auf dem zusammengeführten Stand von `main` ohne Fehler gelaufen (alle Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur an den vier vorgesehenen Stellen). Version 0.6.0.

## Nachtrag 12.12.2026 (21): `REDUCTION.md` um Kriventsov–Weiss ergänzt (kein Lean-Code)

Neuer Abschnitt „Related recent work“: D. Kriventsov, G. S. Weiss, Comm. Pure Appl. Math. 78 (2025), 545–591 (einphasiges Bernoulli-Problem, Lipschitz-stetige kritische Punkte, die keine Minimierer sein müssen; Rektifizierbarkeit des freien Randes und Kompaktheit mit Hausdorff-Konvergenz der freien Ränder). Festgehalten ist, warum das hier nicht unmittelbar greift: zweiphasiges Problem, Stokes-Operator, und an der Kante sind 1-homogene Blow-ups ausgeschlossen, die die dortige Monotonieformel erzwingen würde. Dass die Formel an der Kante versagt, ist eine Erwartung, kein Beweis.

Die Fragen an einen Fachmann sind jetzt vier: L2 (unverändert); L4 an der Kante (Monotonie- oder Frequenzformel für spiralige Blow-ups); L4 abseits der Kante (zweiphasiges Analogon des Kompaktheitssatzes, damit der Sprung 8/9 in den Grenzwert übergeht); L1 (kritischer Punkt statt Minimierer, eventuell über singuläre Störung).

Version 0.6.1: Das Release v0.6.0 wurde auf dem Stand von `main` vor diesem Nachtrag angelegt und enthält noch die `CITATION.cff` mit Version 0.5.0; v0.6.1 führt `CITATION.cff` und `REDUCTION.md` nach. Der Lean-Code ist gegenüber v0.6.0 unverändert.

## Nachtrag 12.12.2026 (22): `DEPENDENCIES.md` auf den Stand v0.6.1 gebracht (kein Lean-Code)

Die Diagramme zeigten noch v0.3.0. Neu: in Diagramm 1 der Reduktionssatz `BADE_of_open_statements` mit den vier offenen Aussagen L1–L4 anstelle von `BADE_reduction`; ein neues Diagramm 2 für die Blow-up-Grenzwerte an der Kante der globalen Strömung (Lipschitz-Schranke, Existenz, schwache Harmonizität, Weylsches Lemma, Harmonizität, Nullstellen auf der Spirale unter BADE 2, Sprung auf jeder Skala, Vermutung für den Sprung im Grenzwert); im Diagramm zum adiabatischen Gesetz ist die Formel erster Ordnung nicht mehr Voraussetzung, sondern aus der Plemelj-Darstellung hergeleitet (erste Ordnung in B′, ohne Fehlerschranke). Das A3-Poster (Artifact „BADE – Abhängigkeitsposter DIN A3“) ist entsprechend erneuert.

## Nachtrag 12.12.2026 (23): Geschwindigkeitsschranke L2 – Produktschranke und Druckschranke (`BADE/SpeedBound.lean`, kein `sorry`)

Die offene Aussage L2 verlangt eine Schranke M der Geschwindigkeit auf der Schicht und nahe der Kante (`SpeedBound F M δ`). Sie ist hier nicht bewiesen, sondern auf schwächere oder gleichwertige Eingaben zurückgeführt. Vorausgesetzt sind jeweils `IsBetzFlow` und, soweit nötig, die Lage der Schicht (`outer_side`, `wake_side`).

- `speeds_le_of_product`: aus a² − b² = 8/9 und ab ≤ P folgt b ≤ √P und a ≤ √(P + 8/9) (allgemein für einen Sprung J ≥ 0: `speeds_le_of_product_jump`).
- `IsBetzFlow.sheet_speed_of_product`: ist das Produkt |v⁺| |v⁻| auf der Schicht höchstens P, so sind beide Geschwindigkeiten dort höchstens √(P + 8/9). `product_le_of_sheet_speed`: umgekehrt gibt die Schranke M die Produktschranke M².
- `IsBetzFlow.sheet_speed_sq_plus`, `IsBetzFlow.sheet_speed_sq_minus`: auf der Schicht ist |v⁺|² = 1 − 2p und |v⁻|² = 1/9 − 2p. `IsBetzFlow.sheet_speed_of_pressure`: aus p ≥ p_min folgt |v⁺| ≤ √(1 − 2p_min) und |v⁻| ≤ √(1/9 − 2p_min).
- `IsBetzFlow.speed_of_pressure`: dieselbe Schranke √(1 − 2p_min) in jedem Punkt der Strömung, der mit der Anströmung verbunden ist oder hinter der Scheibe liegt.
- `IsBetzFlow.speedBound_of_pressure`: p ≥ p_min auf der Schicht und im Abstand < δ von der Kante gibt `SpeedBound F (√(1 − 2p_min)) δ`, wenn dort jeder Punkt der Strömung von einer der beiden Arten ist. p_min < 1/2 muss nicht vorausgesetzt werden; aus |v⁻|² ≥ 0 folgt p_min ≤ 1/18.
- `IsBetzFlow.pressure_ge_of_speed`, `IsBetzFlow.pSheet_ge_of_speed`: umgekehrt gibt |v| ≤ M die Druckschranke p ≥ 1/18 − M²/2. Zusammengefasst in `IsBetzFlow.exists_speedBound_iff_pressure`: unter denselben Voraussetzungen gibt es genau dann eine Geschwindigkeitsschranke, wenn der Druck auf der Schicht und nahe der Kante nach unten beschränkt ist („kein unendlicher Sog“).

Nicht bewiesen: die Produktschranke selbst, also eine Monotonieformel vom Typ Alt–Caffarelli–Friedman für die beiden Phasen (ψ − ψ_e)^± bis an die Kante; eine untere Schranke für den Druck; dass nahe der Kante jeder Punkt der Strömung mit der Anströmung verbunden ist oder hinter der Scheibe liegt (hier Voraussetzung). Die Produktschranke betrifft nur die Schicht, nicht die Strömung nahe der Kante. L2 bleibt offen. In `REDUCTION.md` ist Frage 1 (L2) entsprechend ergänzt.

Zur Zählung: gezählt sind die Module, die `BADE.lean` importiert (ohne `BADE.lean` selbst und ohne die drei `…Statement.lean`-Dateien). Vor diesem Nachtrag waren das 31; die Angabe „32 Module“ in Nachtrag 20 war um eins zu hoch.

Stand: 32 Module, 139 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Auf dem Notebook sind am 12.12.2026 `lake build`, `Axioms.lean` und danach `build-pruefen.bat` ohne Fehler gelaufen (alle 32 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur an den vier vorgesehenen Stellen), auf dem Arbeitszweig, vor dem Zusammenführen mit `main`.

Version 0.7.0: `CITATION.cff` trägt die Version 0.7.0 und erwähnt `SpeedBound`; `DEPENDENCIES.md` zeigt in Diagramm 1 die Rückführung der Geschwindigkeitsschranke (gestrichelter Pfeil, weil Produkt- und Druckschranke unbewiesen sind). Das Release v0.7.0 wird erst nach dem Zusammenführen dieses Standes mit `main` angelegt.

## Nachtrag 13.12.2026 (24): Mittlere Geschwindigkeit, Wirbelstärke ohne Geschwindigkeitsschranke, Kante auf einem Kreisring L4E (`BADE/TransitTime.lean`, kein `sorry`)

Folgerungen aus dem Sprung |v⁺|² − |v⁻|² = 8/9 auf der Schicht, die keine Geschwindigkeitsschranke M brauchen, und eine Fassung L4E der Kantenaussage BADE 2 auf einem endlichen Bereich. „Lage der Schicht“ steht wieder für `outer_side` und `wake_side`.

Bewiesen:

- `betz_jump_algebra`: für a, b ≥ 0 mit a² − b² = 8/9 gilt (a + b)/2 ≥ √2/3, (a − b)(a + b)/2 = 4/9 und a − b ≤ 2√2/3 (allgemein für J > 0: `sqrt_le_of_sq_sub_sq`, `mean_ge_of_sq_sub_sq`, `sub_mul_mean_of_sq_sub_sq`, `sub_le_sqrt_of_sq_sub_sq`; `sqrt_eight_ninths`: √(8/9) = 2√2/3).
- `Flow.meanSpeed_ge_of_jump`, `IsBetzFlow.meanSpeed_ge`: die mittlere Geschwindigkeit (|v⁺| + |v⁻|)/2 auf der Schicht ist mindestens √2/3, sie stagniert nirgends. Ohne Geschwindigkeitsschranke.
- `CoDirectionalOnSheet F` ist eine benannte Voraussetzung (kein Axiom, für keine Strömung bewiesen): in jedem Punkt der Schicht ist v⁻ = c v⁺ mit c ≥ 0. `IsBetzFlow` enthält nur, dass beide einseitigen Geschwindigkeiten tangential sind; damit sind sie parallel, aber nicht notwendig gleich gerichtet. Unter dieser Voraussetzung `Flow.gamma_of_jump_coDirectional`: γ = |v⁺| − |v⁻|, γ · (mittlere Geschwindigkeit) = 4/9, γ ≤ 2√2/3 (`Flow.gamma_eq_sub_of_coDirectional`, `eucl_smul`).
- `IsBetzFlow.gamma_le_of_coDirectional`, `IsBetzFlow.boundedStrength_of_coDirectional`: eine Betz-Strömung mit der Lage der Schicht und gleich gerichteten einseitigen Geschwindigkeiten erfüllt BADE 1 (`BoundedStrength`) mit der Konstanten 2√2/3, ohne Geschwindigkeitsschranke M. Die untere Schranke γ ≥ 4/(9M) aus `Flow.gamma_bounds_betz` braucht weiterhin M.
- `IsBetzFlow.gamma_eq_div_meanSpeed`, `IsBetzFlow.integral_gamma_eq`, `IsBetzFlow.integral_gamma_le`: für 0 < a ≤ b im Schichtparameter ist ∫ₐᵇ γ ds = (4/9) ∫ₐᵇ ds/(mittlere Geschwindigkeit) und ∫ₐᵇ γ ds ≤ (2√2/3)(b − a). Keine Integrierbarkeitsvoraussetzung nötig. Der Parameter s ist in `FlowDefs.lean` nicht als Bogenlänge festgelegt (die Schicht ist eine beliebige reguläre C²-Kurve). Nur wenn s die Bogenlänge ist, bedeutet das „Wirbelmasse = 4/9 × Durchlaufzeit“; diese Deutung ist eine Bemerkung, kein Satz.
- `SpiralEdgeOnAnnulus F θ σ c ρ₀ δ ε` und `L4E F ρ₀ δ ε`: das Spiralgesetz |θ + σ ln ρ − c| ≤ ε in jedem Punkt der Schicht mit ρ₀ ≤ ρ ≤ δ, mit derselben Polardarstellung wie in `SchmidtSparenbergEdge`. Das ist es, was eine numerische Rechnung prüfen kann, die ρ = 0 nie erreicht (aus der Numerik etwa ρ₀ ≈ 10⁻¹³).
- `spiralEdge_param_of_schmidtSparenberg`: aus BADE 2 folgt für jedes ε > 0 ein η > 0, so dass das Gesetz mit Fehler ε für 0 < s < η gilt. Der Grenzwert in `SchmidtSparenbergEdge` ist in s → 0⁺ genommen, nicht in ρ → 0; daher zunächst eine Parameterschranke.
- `EdgeOnlyAtStart F` (Voraussetzung): für s ≥ η hält die Schicht einen positiven Abstand von der Kante. `IsBetzFlow.edgeOnlyAtStart` leitet sie aus `IsBetzFlow` her, wenn kein Punkt der Schicht mit s > 0 der Kantenpunkt selbst ist (Kompaktheit auf [η, K], und weit stromab x ≥ 1). Hilfssätze `abs_fst_le_rho`, `rho_pos_of_ne`, `continuous_rho`.
- `spiralEdge_annulus_of_schmidtSparenberg`, `L4E_of_schmidtSparenberg`: BADE 2 und `EdgeOnlyAtStart` geben für jedes ε > 0 ein δ > 0, so dass L4E auf jedem Kreisring ρ₀ ≤ ρ ≤ δ gilt (L4 ⇒ L4E).
- `SpiralEdgeOnAnnulus.winding`: für zwei Punkte der Schicht im Kreisring ist |(θ₁ − θ₂) + σ (ln ρ₁ − ln ρ₂)| ≤ 2ε (Windungszahl).

Nicht bewiesen: L4E für die gesuchte Strömung (es folgt aus der offenen Aussage L4 und ersetzt sie im Reduktionssatz nicht); die Gleichrichtung `CoDirectionalOnSheet`; eine endliche Länge der Schicht nahe der Kante. Aus L4E folgt keine Schranke für die Bogenlänge im Kreisring: die Nähe des Winkels zum Spiralgesetz ist eine C⁰-Aussage und kontrolliert die Länge der Kurve nicht (sie kann um die Spirale oszillieren). Auch die Formel ds/dρ = √(1 + B⁻²) gilt nur für die exakte Spirale und ist hier nicht verwendet. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 33 Module, 163 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Version 0.8.0: `CITATION.cff` trägt die Version 0.8.0 und erwähnt `TransitTime`. Das Release v0.8.0 wird erst nach dem Zusammenführen dieses Standes mit `main` angelegt.

Korrektur: die Voraussetzung `CoDirectionalOnSheet` ist an der Kante voraussichtlich verletzt; die Überschrift „Wirbelstärke ohne Geschwindigkeitsschranke“ war irreführend. Siehe Nachtrag 26.

## Nachtrag 14.12.2026 (25): Axiale Impulsbilanz L3 auf zwei schwächere Voraussetzungen zurückgeführt (`BADE/MomentumBalance.lean`, kein `sorry`)

Entscheidung vom 14.12.2026: Variante A. L3 (`OpenFroude`: 4/9 = 2ψ_e (1 − u_w)) wird nicht bewiesen, sondern auf zwei getrennt benannte, schwächere Aussagen zurückgeführt (`Prop`-Definitionen, keine Axiome). Kontrollvolumen je Radiant: der Zylinder [x₁, x₂] × [0, R] mit x₁ < 0 < x₂, R > 1 (`DiscCylinder`), der die Scheibe enthält. Flüsse: `Flow.endMom`, `Flow.endMass` (Stirnflächen), `Flow.mantleMom`, `Flow.mantleMass` (Mantel).

- `CylinderMomentumBalance F` (L3a): für jeden solchen Zylinder ist der Netto-Axialimpulsfluss durch den Rand (Stirnflächen mit Druck, Mantel) gleich der Scheibenkraft −(4/9)·(1/2) = −2/9. Ersetzt den Gaußschen Satz über die Schicht hinweg bis zur Kante; schließt eine an der Kante konzentrierte Kraft aus. Erwähnt ψ_e, u_w, r_w nicht.
- `FarFieldDecay F uw rw` (L3b): längs einer Folge solcher Zylinder mit x₁ → −∞, x₂ → +∞, R → ∞ (`CylinderRegular`: Ränder bis auf abzählbare Mengen im Strömungsgebiet, Flüsse integrierbar) gehen die Impuls- und Massenflüsse der Stirnflächen gegen die des idealisierten Fernfelds (stromauf u = 1, p = 0; stromab u = u_w für r < r_w, u = 1 außen, p = 0), und auf dem Mantel ist |u − 1| ≤ η mit η · ∫|R v| dx → 0. Erwähnt 4/9 nicht.
- Entwurfsentscheidung: alle Grenzwerte längs einer gemeinsamen Folge, keine Reihenfolge der Grenzübergänge in x₁, x₂, R; L3a wird nur längs dieser Folge gebraucht, ist aber für alle Zylinder formuliert.

Bewiesen:

- `IsStreamFunction.cylinder_mass_balance`: Massenbilanz des Zylinders über Schicht und Scheibe hinweg aus der Stromfunktion (Stirnfläche = ψ(x, R), Mantel = −(ψ(x₂, R) − ψ(x₁, R))). Der Mantel-Massenfluss wird also nicht vorausgesetzt.
- `mantle_mom_sub_mass_le`: |Mantelimpuls − Mantelmasse| ≤ η ∫|R v|. Der Mantel-Impulsfluss folgt aus dem Massenfluss und u → 1.
- `froude_of_momentum_balance`: L3a ∧ L3b ∧ `IsStreamFunction` ∧ ψ_e = u_w r_w²/2 ⇒ 4/9 = 2ψ_e (1 − u_w).
- `BetzCore.psi_e_eq`: ψ_e = u_w r_w²/2 aus `BetzCore` (über `psi_e_far_wake`), nicht erneut vorausgesetzt.
- `OpenMomentumBalance`, `OpenFarFieldDecay` (L3a, L3b für jede `BetzCore`-Strömung), `openFroude_of_open`: sie implizieren `OpenFroude`.
- `BADE_of_open_statements'`, `BADE_conjecture_of_open_statements'`: der Reduktionssatz mit L3 ersetzt durch L3a und L3b. Der alte Satz `BADE_of_open_statements` ist unverändert.
- `farField_consistent`: die Fernfeldwerte (u_w² − 1) r_w²/2 + (1 − u_w) r_w²/2 ergeben bei u_w = 1/3, r_w = √2 genau −2/9. Nur eine Zahlenprüfung, keine Aussage über die Erfüllbarkeit.

Nicht bewiesen: L3a aus `IsBetzFlow` (Gaußscher Satz auf einem von der Schicht bis zur Kante begrenzten Gebiet, Fehlen einer Kantenkraft – hängt mit L2 zusammen); L3b (Asymptotik der Außenströmung, quellartiges Abklingen, Nachlauf auf der Stirnfläche); dass eine wirkliche Strömung die Voraussetzungen erfüllt. Die BADE-Vermutung bleibt unbewiesen.

Stand: 34 Module, 171 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Version 0.9.0: `CITATION.cff` trägt die Version 0.9.0 und erwähnt `MomentumBalance`. Das Release v0.9.0 wird erst nach dem Zusammenführen dieses Standes mit `main` angelegt.

## Nachtrag 14.12.2026 (26): Korrektur zu Nachtrag 24 – gleich und entgegen gerichtete Geschwindigkeiten auf der Schicht (`BADE/CounterFlow.lean`, kein `sorry`)

Anlass: Nachtrag 24 hat mit der Überschrift „Wirbelstärke ohne Geschwindigkeitsschranke“ und mit der Formulierung im Abstract von `CITATION.cff` („so that item (1) no longer needs a speed bound“) den Eindruck erweckt, BADE 1 (beschränkte Wirbelstärke) sei bis auf eine harmlose Zusatzannahme erledigt. Das war irreführend. Die Zusatzannahme `CoDirectionalOnSheet` (die Geschwindigkeit auf der Nachlaufseite ist ein NICHTNEGATIVES Vielfaches der äußeren) ist an der Kante voraussichtlich falsch: in der Schmidt–Sparenberg-Spirale multipliziert ein Umlauf um die Kante die Geschwindigkeit mit −e^(−π) (`ssVel_add_two_pi`), auf der Schicht sind die beiden einseitigen Geschwindigkeiten also entgegengesetzt gerichtet. Numerische Ergebnisse (Manuskript in Vorbereitung) zeigen auf der Schicht einen Staupunkt der Nachlaufströmung, mit gleicher Richtung auf der einen und entgegengesetzter Richtung auf der anderen Seite. Die Sätze aus `TransitTime.lean` bleiben als Implikationen richtig und sind im Wortlaut unverändert; `boundedStrength_of_coDirectional` ist aber auf die vermutete Strömung nahe der Kante nicht anwendbar. Korrigiert sind die Docstrings in `TransitTime.lean`, die Überschrift und eine Einschränkung im README, das Abstract in `CITATION.cff`.

Bewiesen (neu, `BADE/CounterFlow.lean`):

- Algebra (`sum_mul_half_sub_of_betz_jump`, `sum_ge_of_betz_jump`, `sum_eq_iff_of_betz_jump`): für a, b ≥ 0 mit a² − b² = 8/9 ist (a + b)(a − b)/2 = 4/9, a + b ≥ 2√2/3, und a + b = 2√2/3 genau dann, wenn b = 0.
- `IsBetzFlow.collinearOnSheet`: für eine Betz-Strömung mit der Lage der Schicht gilt `CollinearOnSheet F`, d. h. v⁻ = c v⁺ mit reellem c beliebigen Vorzeichens. Beweis: beide einseitigen Geschwindigkeiten stehen senkrecht auf der Normalen (`sheet_tangentPlus`, `sheet_tangentMinus`), die Normale ist wegen `sheet_regular` nicht null (`IsBetzFlow.normal_ne_zero`), und v⁺ ≠ 0 wegen des Sprungs 8/9 (`Flow.velPlus_ne_zero_of_jump`). Keine zusätzliche Voraussetzung.
- In einem Punkt mit v⁻ = c v⁺ und Sprung 8/9: c² < 1, γ = (1 − c)|v⁺|, γ²(1 + c) = (8/9)(1 − c) (`Flow.coeff_sq_lt_one`, `Flow.gamma_eq_coeff`, `Flow.gamma_sq_coeff`). Mit dem vorzeichenbehafteten Mittel `Flow.signedMean` (Komponente von (v⁺ + v⁻)/2 in Richtung v⁺, ohne Wahl definiert; gleich (1 + c)|v⁺|/2) gilt γ · signedMean = 4/9 für BEIDE Vorzeichen von c (`Flow.gamma_mul_signedMean`).
- γ ≤ 2√2/3 ⇔ c ≥ 0; γ ≥ 2√2/3 ⇔ c ≤ 0; γ > 2√2/3 ⇔ c < 0 (`Flow.gamma_le_iff_coeff_nonneg`, `Flow.gamma_ge_iff_coeff_nonpos`, `Flow.gamma_gt_iff_coeff_neg`). `Flow.gamma_eq_iff_stagnation`: γ = 2√2/3 ⇔ c = 0 ⇔ v⁻ = 0, der Wert 2√2/3 wird also genau in einem Staupunkt der Nachlaufströmung auf der Schicht angenommen.
- `IsBetzFlow.sheet_trichotomy`: in jedem Punkt der Schicht gilt genau einer der Fälle Staupunkt (v⁻ = 0, γ = 2√2/3), gleich gerichtet (c > 0, γ < 2√2/3), entgegen gerichtet (c < 0, γ > 2√2/3).
- `CounterDirectionalAt F s` (v⁻ = c v⁺ mit c < 0). `Flow.not_coDirectional_of_counterDirectionalAt`, `IsBetzFlow.not_coDirectional_of_counterDirectionalAt`: Gegenrichtung in einem Punkt mit Sprung widerlegt `CoDirectionalOnSheet F` und gibt dort γ > 2√2/3.
- Schmidt–Sparenberg-Modell: `ss_wake_eq_neg_exp_mul`, `ss_counterDirectional` (auf der Schicht ist die konjugierte Geschwindigkeit der Nachlaufseite −e^(−π) mal die äußere, in jedem Punkt entgegen gerichtet); `ss_sheet_strength_betz` (mit V = `ssSpeed (8/9)` ist die Wirbelstärke V(1 + e^(−π)) und echt größer als 2√2/3); `ss_sheet_strength_sq` (γ² = (8/9)(1 + e^(−π))/(1 − e^(−π))); `ss_strength_mul_signedMean` (γ mal das vorzeichenbehaftete Mittel (1 − e^(−π))V/2 ist 4/9).

Nicht bewiesen: dass eine globale Strömung mit L4 (`SchmidtSparenbergEdge`) nahe der Kante entgegen gerichtet ist – L4 betrifft nur die Geometrie der Schicht, die Verbindung zu den Geschwindigkeiten auf der Schicht ist nicht bewiesen; Existenz oder Lage eines Staupunkts der Nachlaufströmung auf der Schicht für irgendeine Strömung; eine Schranke für γ im entgegen gerichteten Teil. BADE 1 folgt damit weiterhin nicht ohne Geschwindigkeitsschranke; die Schranken aus `Flow.gamma_bounds_betz` (mit M) bleiben der Weg. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 35 Module, 204 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Version 0.9.1: `CITATION.cff` trägt die Version 0.9.1 mit korrigiertem Abstract; `DEPENDENCIES.md` auf den Stand v0.9.1 gebracht (TransitTime, MomentumBalance, CounterFlow). Ein Release v0.9.1 wird erst nach dem Zusammenführen mit `main` angelegt. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 14.12.2026 ohne Fehler gelaufen (alle 35 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur in den drei Statement-Dateien).

## Nachtrag 15.12.2026 (27): Die gestörte adiabatische ODE (`BADE/AdiabaticODE.lean`, kein `sorry`)

Anlass: Hinweis von Prof. G. S. Weiss auf die Methode „Potential Theoretic Reduction to ODE“ (Li, Lin, Weiss, Xie, arXiv:2608.18913; angewandt von Kriventsov und Weiss auf das radiale Stefan-Problem, arXiv:2610.05434). Dort wird eine Darstellungsformel auf dem freien Rand ausgewertet; daraus entsteht eine gestörte Integralgleichung für das Profil, und die letzten Schritte (ODE-Analyse, „Tauber-Schritt“) führen von der gestörten Gleichung zur Asymptotik. Für BADE ist das adiabatische Gesetz B′ = −2B³ (ξ = ln ρ) die zugehörige ODE; die tatsächliche Schicht kann es höchstens bis auf einen Fehler erfüllen. Dieser Nachtrag formalisiert das Analogon der letzten Schritte in der einfachsten Form.

Bewiesen:

- `tendsto_div_of_tendsto_hasDerivAt`: f′ → L für x → ∞ ⇒ f(x)/x → L. Hilfssätze `monotoneOn_of_hasDerivAt_nonneg`, `antitoneOn_of_hasDerivAt_nonpos`, `hasDerivAt_inv_sq` (Ableitung von 1/B² ist −2B′/B³).
- `adiabatic_rate_of_limit`: B > 0 und B′/B³ → −2 ⇒ 4ξB² → 1, also B ~ (4 ln ρ)^(−1/2). Über die Größe von B wird nichts vorausgesetzt; `adiabatic_sq_tendsto_zero`: B² → 0 folgt. `adiabatic_rate_in_rho`: dasselbe in ρ.
- `inner_rate_of_adiabatic_limit`: Aus der Folgerung von `adiabatic_inner_conjecture` (B = −Θ′ > 0, differenzierbar, B′/B³ → −2) folgt 4ξB² → 1.
- `adiabatic_log_correction`: B → 0 und |B′/B³ + 2| ≤ cB² für große ξ ⇒ |1/B² − 4ξ| ≤ K + c ln ξ. Der Fehler O(B²) verschiebt 1/B² also nur um einen Logarithmus.
- `adiabatic_range_bound`: auf einem endlichen Bereich [ξ₁, ξ₂] (Form von `AdiabaticOnRange`): aus |B′/B³ + 2| ≤ cB² und cB² ≤ β folgt |1/B(ξ₂)² − 1/B(ξ₁)² − 4(ξ₂ − ξ₁)| ≤ 2β(ξ₂ − ξ₁).

Nicht bewiesen: die gestörte Gleichung selbst für die Schicht, also die Herleitung aus der Biot–Savart-/Plemelj-Darstellung mit Fehlerschranke (das wäre der Kern einer Übertragung der Methode von Li–Lin–Weiss–Xie); `adiabatic_inner_conjecture` und `adiabatic_betz_conjecture` bleiben Vermutungen. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 36 Module, 214 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Version 0.10.0: `CITATION.cff` trägt die Version 0.10.0 und erwähnt `AdiabaticODE`; das Release v0.10.0 wird erst nach dem Zusammenführen mit `main` angelegt. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 15.12.2026 ohne Fehler gelaufen (alle 36 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur in den drei Statement-Dateien).

## Nachtrag 15.12.2026 (28): Der Kantenzustand als Attraktor nach innen (`BADE/EdgeAttraction.lean`, kein `sorry`)

Anlass: Vorschlag, L4 über die gestörte ODE zu beweisen („jede Lösung, die in die Kante läuft, wird exponentiell gegen den Fixpunkt B = B_* gezogen“). Geprüft: B_* = 1 (Schmidt–Sparenberg) ist tatsächlich ein Fixpunkt der Formel erster Ordnung, und numerisch hat die Rate dort die Steigung etwa +0,98, also Anziehung für ξ = ln ρ → −∞. Aber: die Formel erster Ordnung ist für kleines B und langsame Änderung hergeleitet; nahe B = 1 ist B″ so groß wie B′ und wird vernachlässigt, die Steigung ist daher nicht verlässlich; die richtige Linearisierung ist das Modenproblem aus `NeutralModes.lean`. „Jede Lösung“ ist zu stark (nur Lösungen, die nahe B = 1 bleiben). Formalisiert ist der richtige Kern als Implikation.

Bewiesen:

- `adR_one`, `adP_one`, `adH_kappa_one_im`, `adRate_one`: B = 1 ist Fixpunkt der Formel erster Ordnung (κ = 1 + i, e^(−2πκ) = e^(−2π) reell, Im h = 0). `adM_one`, `one_half_lt_adM_one`: dort M = 1/(1 − e^(−2π)) − ½ > ½. (Im h verschwindet auch bei B = 1/√3 und B = √3, dort M < ½, nicht zulässig; nicht formalisiert.)
- `backward_exp_attraction`: (B − B*)B′ ≥ μ(B − B*)² auf (−∞, ξ₀] ⇒ |B(ξ) − B*| ≤ |B(ξ₀) − B*| e^(μ(ξ − ξ₀)).
- `tendsto_atBot_of_hasDerivAt_exp_bound`: |g′| ≤ C e^(μξ) auf (−∞, ξ₀] ⇒ g hat einen Grenzwert bei −∞.
- `spiral_of_exp_rate`, `spiral_of_backward_attraction`: |B − 1| ≤ C e^(μξ) bzw. die Anziehungsungleichung mit B* = 1, μ > 0 ⇒ Θ(ln ρ) + ln ρ → c für ρ → 0⁺ (Spiralaussage von L4 für den Polarwinkel Θ).

Nicht bewiesen (das ist der eigentliche Inhalt von L4): dass die Betz-Schicht nahe der Kante die Anziehungsungleichung oder überhaupt eine ODE erfüllt; dass sie bis zur Kante nahe B = 1 bleibt; die Verbindung von Θ mit `SchmidtSparenbergEdge F` für eine Strömung F. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 37 Module, 224 Einträge in `Axioms.lean`, nur die drei Standardaxiome. Version 0.11.0: `CITATION.cff` trägt die Version 0.11.0 und erwähnt `EdgeAttraction`; das Release v0.11.0 wird erst nach dem Zusammenführen mit `main` angelegt. Der vollständige Build auf dem Notebook (`build-pruefen.bat`) ist am 15.12.2026 ohne Fehler gelaufen (alle 37 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, `sorry` nur in den drei Statement-Dateien).

## Nachtrag 16.12.2026 (29): Ein Staupunkt der Nachlaufströmung auf der Schicht (`BADE/StagnationPoint.lean`, kein `sorry`)

Anlass: Die Notiz „The vortex sheet of the Betz-loaded actuator disc from the far wake to the edge“ (1.12.2026, Abschn. 6.2) beschreibt zwischen der langsam drehenden Spirale (Nachlaufseite gleich gerichtet) und dem Kantenzustand (Schmidt–Sparenberg, entgegen gerichtet) genau einen Staupunkt der Nachlaufströmung auf der Schicht, mit V_in = 0, V_out = λ, V_t,m = λ/2. Formalisiert ist die Existenz über den Zwischenwertsatz; die Eindeutigkeit (Nullstellenzählung mit dem Argumentprinzip für q̄²) nicht.

Bewiesen:

- `exists_zero_of_sign_change`: f stetig auf [a, b], f(a) < 0 < f(b) ⇒ Nullstelle in (a, b). `exists_last_zero_of_sign_change`: es gibt eine größte Nullstelle t, und f > 0 auf (t, b].
- `exists_stagnation_of_sign_change`: skalare Form für allgemeine Last: V_out ≥ 0, V_out² − V_in² = λ², V_in (mit Vorzeichen) stetig, an einem Ende negativ, am anderen positiv ⇒ es gibt einen Punkt mit V_in = 0, V_out = λ, Mittel λ/2, Stärke λ. `stagnation_strength_mul_mean`: dort Stärke mal Mittel = λ²/2 = −b.
- `Flow.signedWake`: Komponente von v⁻ in Richtung v⁺, ohne Wahl definiert; gleich c|v⁺| bei v⁻ = c v⁺ (`Flow.signedWake_eq_coeff`); stetig, wo v⁺, v⁻ stetig sind und v⁺ ≠ 0 (`Flow.continuousOn_signedWake`). `Flow.values_at_stagnation`: bei v⁻ = 0 und Sprung 8/9 ist |v⁺| = γ = 2√2/3 und das vorzeichenbehaftete Mittel √2/3.
- `Flow.exists_stagnation_on_sheet`: auf [s₁, s₂] Sprung 8/9, Kollinearität, Stetigkeit von v⁺ und v⁻, entgegen gerichtet in s₁, gleich gerichtet (c > 0, `CoDirectionalAt`) in s₂ ⇒ es gibt einen äußersten Staupunkt t ∈ (s₁, s₂) mit diesen Werten, und auf (t, s₂] ist die Strömung gleich gerichtet. `IsBetzFlow.exists_stagnation_on_sheet`: dasselbe für eine Betz-Strömung mit der Lage der Schicht; Sprung und Kollinearität sind dann bewiesen (Nachtrag 26).
- `IsBetzFlow.exists_stagnation_of_edge_counterflow`: Randform – entgegen gerichtet in allen Schichtpunkten nahe der Kante (s → 0⁺) statt in einem Punkt s₁. `IsBetzFlow.exists_stagnation_of_gamma`: dieselbe Aussage mit γ > 2√2/3 in s₁ und γ < 2√2/3 in s₂.

Benannte Voraussetzungen (für keine Strömung bewiesen): Stetigkeit der einseitigen Geschwindigkeiten längs der Schicht; Gegenrichtung nahe der Kante (im Schmidt–Sparenberg-Modell wahr, `ss_counterDirectional`; dass eine globale Strömung nahe der Kante in diesem Zustand ist, ist nicht bewiesen, `SchmidtSparenbergEdge` betrifft nur die Geometrie); Gleichrichtung in einem Punkt weiter außen (die Werte des fernen Nachlaufs aus `betz_far_wake` sind nicht auf die einseitigen Grenzwerte auf der Schicht übertragen).

Nicht bewiesen: Eindeutigkeit des Staupunkts (Argumentprinzip, Windungszahlen 0 und −1, Abschn. 6.2 der Notiz); seine Lage; die Existenz der Verbindung selbst. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 38 Module, 235 Einträge in `Axioms.lean`. Version 0.12.0: `CITATION.cff` trägt die Version 0.12.0 und erwähnt `StagnationPoint`; das Release v0.12.0 wird erst nach dem Zusammenführen mit `main` angelegt. Build: Auf dem Notebook (`build-pruefen.bat`, 16.12.2026) ohne Fehler: alle 38 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 235 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien. Die CI auf GitHub ist ebenfalls grün. Korrektur beim Bauen: `IsClosed.csSup_mem` statt `IsClosed.sSup_mem`.

## Nachtrag 16.12.2026 (30): Die Schicht liegt auf der Stromlinie ψ = ψ(E) (`BADE/SheetStreamline.lean`, kein `sorry`)

Anlass: Frage, ob bewiesen ist, dass die Wirbelschicht auf der Stromlinie ψ = ψ_E liegt. Bisher nicht: Das war das Feld `IsStreamFunction.sheet : ψ(Γ(s)) = ψe` für s > 0, vorausgesetzt zusammen mit der Existenz von ψ (in `BetzCore` Teil des Feldes `stream`, also von L1). Jetzt ist es hergeleitet; das Feld ist durch eine Regularitätsvoraussetzung an ψ ersetzt, und der Wert ist als ψe = ψ(E) bestimmt.

Bewiesen:

- `fderiv_apply_of_agree`: Ist φ in einem Punkt p der Strömung differenzierbar und stimmt nahe p mit ψ überein, so ist dφ(p)·T = T₁(−r v) + T₂(r u).
- `fderiv_tangent_eq_zero`: Stimmt die C¹-Funktion φ nahe Γ(s) auf einer Seite (längs der Normalen) mit ψ überein, so ist ∇φ(Γ(s)) der einseitige Grenzwert von (−r v, r u), also r mal die um einen rechten Winkel gedrehte einseitige Geschwindigkeit. Diese ist tangential (`sheet_tangentPlus`, `sheet_tangentMinus`), also dφ(Γ(s))·Γ′(s) = 0.
- `hasDerivAt_psi_along_sheet`: d/ds ψ(Γ(s)) = 0 für s > 0.
- `psi_sheet_eq_edge`: ψ(Γ(s)) = ψ(E) für alle s > 0 (Konstanz auf (0, ∞) mit dem Mittelwertsatz, Wert aus Γ(s) → E für s → 0⁺, `sheet_start`, und der Stetigkeit von ψ).
- `IsStreamFunctionOffSheet.toIsStreamFunction`: `IsStreamFunction F ψ (ψ E)`; `IsStreamFunction.toOffSheet`: Umkehrung für die übrigen Felder; `BetzCore.of_offSheet`: `BetzCore` mit ψe = ψ(E), ohne das Feld `sheet` vorauszusetzen.

Benannte Voraussetzungen (für keine Strömung bewiesen):

- `IsStreamFunctionOffSheet F ψ`: die Felder von `IsStreamFunction` ohne `sheet` (Stetigkeit auf r ≥ 0, ∂ψ/∂r = r u, ∂ψ/∂x = −r v im Strömungsgebiet, ψ = 0 auf der Achse).
- `SheetOneSidedC1 F ψ`: ψ ist von einer Seite C¹ bis an die Schicht, lokal: Zu jedem Schichtpunkt Γ(s) gibt es eine C¹-Funktion φ auf einer offenen Umgebung, die nahe Γ(s) auf der Schicht mit ψ übereinstimmt und nahe den Punkten Γ(s) + ε n(s) des Strömungsgebiets für alle kleinen ε > 0 oder für alle kleinen ε < 0 mit ψ übereinstimmt. Eine Seite genügt; die Seite darf längs der Schicht wechseln.

Einordnung: Die neue Voraussetzung ist anderer Art als das ersetzte Feld. Sie sagt nichts darüber, wo die Schicht liegt, sondern nur, dass ψ bis an die Schicht eine klassische (einseitig C¹) Funktion ist. Logisch schwächer ist sie nicht: Das Feld `sheet` folgt nicht aus ihr allein (es braucht die Tangentialität aus `IsBetzFlow`), und umgekehrt folgt sie nicht aus `IsStreamFunction`. Die Glattheit der Schicht selbst (C² für s > 0, `sheet_smooth`, regulär, `sheet_regular`) bleibt ein Feld von `IsBetzFlow` und ist nicht hergeleitet; an der Kante (s → 0⁺) wird nur Γ(s) → E verlangt. L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 39 Module, 242 Einträge in `Axioms.lean`. Version 0.13.0: `CITATION.cff` trägt die Version 0.13.0 und erwähnt `SheetStreamline`; das Release v0.13.0 wird erst nach dem Zusammenführen mit `main` angelegt. Build: Auf dem Notebook (`build-pruefen.bat`, 16.12.2026) ohne Fehler: alle 39 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 242 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien.

## Nachtrag 17.12.2026 (31): Die Zirkulationsdichte der Schicht hat ein festes Vorzeichen (`BADE/FixedSignOfGammaOnSheet.lean`, kein `sorry`)

Anlass: Frage, ob γ > 0 auch im Gegenstrombereich gilt und ob daraus eine Vorzeichenbedingung à la Delort für L1 folgt. `Flow.gamma` ist der Betrag |v⁺ − v⁻|; für die Wirbelschichttheorie zählt aber die vorzeichenbehaftete Zirkulationsdichte, die Tangentialkomponente des Sprungs, `Flow.signedGamma s = (v⁺ − v⁻)·Γ′(s)/|Γ′(s)|`.

Bewiesen:

- `Flow.jump_dot_velPlus_pos`: Mit Sprung 8/9 und v⁻ = c v⁺ ist (v⁺ − v⁻)·v⁺ = (1 − c)|v⁺|² > 0, für beide Vorzeichen von c. Der Sprung zeigt also stets in Richtung der Außengeschwindigkeit.
- `IsBetzFlow.velPlus_parallel_tangent`: v⁺ ist ein Vielfaches der Tangente Γ′(s) (`sheet_tangentPlus`, `sheet_regular`).
- `Flow.signedGamma_pointwise`, `IsBetzFlow.signedGamma_pointwise`: In jedem Schichtpunkt einer Betz-Strömung mit der Lage der Schicht ist γ > 0, |signedGamma| = γ, und signedGamma hat das Vorzeichen der Tangentialkomponente v⁺·Γ′(s) (`Flow.tangentialPlus`), die nicht verschwindet. Keine weitere Voraussetzung.
- `fixed_sign_of_ne_zero`: Eine stetige, nirgends verschwindende Funktion auf einer zusammenhängenden Menge hat ein Vorzeichen (Zwischenwertsatz). `IsBetzFlow.continuousOn_tangent`: Γ′ ist für s > 0 stetig (C²-Schicht); `IsBetzFlow.continuousOn_tangentialPlus`.
- `IsBetzFlow.signedGamma_fixed_sign_on`: Auf jedem zusammenhängenden S ⊆ (0, ∞), auf dem v⁺ stetig ist, gibt es ein σ = ±1 mit signedGamma = σ γ, γ > 0 und σ·(v⁺·Γ′) > 0. `IsBetzFlow.signedGamma_fixed_sign`: dasselbe längs der ganzen Schicht s > 0, also auch im Gegenstrombereich innerhalb des Staupunkts.
- `IsBetzFlow.signedGamma_eq_gamma_of_one_point`: Ist zusätzlich v⁺·Γ′ > 0 in einem Punkt, so ist σ = 1, also signedGamma = γ > 0 überall.
- `IsBetzFlow.signedGamma_same_sign_counter_co`: In einem entgegen gerichteten und einem gleich gerichteten Punkt haben die Zirkulationsdichten dasselbe Vorzeichen; der Richtungswechsel der Nachlaufströmung am Staupunkt ändert das Vorzeichen der Wirbelstärke nicht.

Benannte Voraussetzungen (für keine Strömung bewiesen): die Lage der Schicht (`outer_side`, `wake_side`, wie in `CounterFlow`) und die Stetigkeit von v⁺ längs der Schicht. Die Stetigkeit von v⁻ (in `StagnationPoint` gebraucht) wird nicht benutzt.

Einordnung: Das ist eine Aussage über eine als existent vorausgesetzte Lösung; L1 wird damit nicht bewiesen. Für einen Existenzbeweis über die Kompaktheit von Wirbelschichten (Delort) bräuchte man das feste Vorzeichen gleichmäßig für Näherungslösungen, bevor ein Grenzwert existiert; Delorts Satz betrifft das ebene Anfangswertproblem, nicht das stationäre achsensymmetrische Problem mit Kraftterm auf der Scheibe; und eine schwache Lösung mit Maß-Wirbelstärke legt die Schicht noch nicht auf die Stromlinie ψ = ψ(E). Das Gesamtvorzeichen der azimutalen Wirbelstärke hängt von Konventionen ab (Wahl der Normalen, Orientierung von s). L1–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 40 Module, 254 Einträge in `Axioms.lean`. Version 0.14.0: `CITATION.cff` trägt die Version 0.14.0 und erwähnt `FixedSignOfGammaOnSheet`; das Release v0.14.0 wird erst nach dem Zusammenführen mit `main` angelegt. Nebenbei korrigiert: Der Kopf der README nannte noch 224 Ergebnisse (vor diesem Modul waren es 242), jetzt 254. Build: Auf dem Notebook (`build-pruefen.bat`, 17.12.2026) ohne Fehler: alle 40 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 254 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien.

## Nachtrag 17.12.2026 (32): L1 zerlegt in regularisierte Existenz und Grenzübergang (`BADE/RegularizedLoading.lean`, kein `sorry`)

Anlass: Vorschlag des Nutzers, den Drucksprung zur Kante hin glatt zu regularisieren, g_ε(r) = 1 − exp(−(1 − r)/ε), und dann ε → 0 gehen zu lassen. Vorher Literaturrecherche (Projektnotiz `recherche/L1-glatte-Belastung-Literatur.md`): kein strenges Existenzresultat für die Wirkscheibe; strenge Verwandte (Strahlen mit Wirbelstärke, Wirbelringe, Alber 1992) beziehen H(ψ) aus Zuströmdaten oder geben die Wirbelstärkefunktion vor; Grenzübergänge Wirbelzone → Wirbelschicht gibt es nur für geschlossene Schichten.

Ansatz: Lastprofil g (`LoadProfile`: C¹, auf [0, 1] fallend, 0 ≤ g ≤ 1, g(1) = 0; Beispiel `expLoad`). Für festes g ist die Schicht eine Wirbelzone, kein freier Rand: Im Nachlauf gilt L ψ = r² H′(ψ) mit H(ψ) = H₀ − (4/9) g(R(ψ)), R die Umkehrung der Spur ψ(0, ·), außerhalb L ψ = 0 (`stokesL`, mit `d11`, `d2`, `d22` aus `BlowUpEquation`).

Benannte offene Aussagen (nicht bewiesen):

- `RegularizedBetzFlow g H₀ R ψ ψE` mit zwei starken Annahmen: `disc_through` (ψ(0, ·) streng wachsend auf [0, 1], keine Rückströmung durch die Scheibe) und `eq_wake` (H = H(ψ) im ganzen Nachlauf; das ist die formale Fassung von „keine geschlossenen Stromlinien im Nachlauf“). `UniformBounds` S1–S4: lokale Energie, Geschwindigkeit fern der Wirbelzone und der Kante, lokale Masse der Wirbelstärke, c ≤ ψE ≤ Cψ. Bewusst keine Lipschitz-Schranke bis an die Kante (L2) und nichts zur Form der Schicht an der Kante (L4).
- **L1a** `OpenRegularizedExistence gfam`: für alle kleinen ε eine solche Strömung zur Last gfam ε, mit von ε unabhängigen Schranken.
- **L1b-i** `OpenSheetCompactness gfam`: längs εₙ → 0 lokal gleichmäßige Konvergenz gegen einen Grenzwert, der außerhalb der Niveaumenge {x ≥ 0, ψ = ψE} L-harmonisch ist (`SheetLimit`).
- **L1b-ii** `OpenSheetStructure gfam`: ein solcher Grenzwert ist Stromfunktion einer Strömung mit `BetzCore` (Schicht als C²-Kurve ab der Kante, einseitige Geschwindigkeiten, Sprung, Fernfeld). Das ist der schwere Teil (Zweiphasen-Kompaktheit mit Erhalt der Sprungbedingung, vgl. Frage 3 in REDUCTION.md). Die Familie ist Eingabe, damit benutzt werden kann, dass die Lasten gegen die Betz-Last gehen.

Bewiesen:

- `openExistence_of_regularized`: L1a ∧ L1b-i ∧ L1b-ii ⊢ L1. `BADE_of_regularized`: der Reduktionssatz mit L1 ersetzt durch diese drei Aussagen (der alte Satz bleibt unverändert).
- `RegularizedBetzFlow.stokesL_nonneg`: Mit g′ ≤ 0 und R′ ≥ 0 ist L ψ ≥ 0 in jedem glatten Punkt des Nachlaufs; die Wirbelstärke hat dort ein festes Vorzeichen (Eingang für ein Delort-Argument).
- `headOf_monotoneOn`, `headOf_hasDerivAt`, `headOf_total`, `headOf_total_le`: H ist in ψ monoton und ändert sich über den Nachlauf um (4/9)·g(0) ≤ 4/9.
- `expLoad_loadProfile`, `expLoad_hasDerivAt`, `expLoad_tendsto_one`, `expLoad_approx`, `expLoad_total_tendsto`: g_ε ist ein Lastprofil, g_ε → 1 auf [0, 1), und die Gesamtänderung von H strebt gegen 4/9.

Einordnung: Logisch ist das, wie L3 ⇐ L3a + L3b, eine Zerlegung in benannte offene Aussagen; bewiesen ist nur die Implikation und die elementaren Eigenschaften der Last. Ob eine regularisierte Lösung ohne Rückströmung durch die Scheibe und ohne geschlossene Stromlinien existiert, ist unbekannt; der Gegenstrom nahe der Kante in der scharfen Lösung mahnt hier zur Vorsicht. Das gleichmäßige Fernfeld ist nicht Teil von S4, sondern muss in L1b-i/L1b-ii mitbewiesen werden. L2–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 41 Module, 266 Einträge in `Axioms.lean`. Version 0.15.0: `CITATION.cff` trägt die Version 0.15.0 und erwähnt `RegularizedLoading`; das Release v0.15.0 wird erst nach dem Zusammenführen mit `main` angelegt. Build: Auf dem Notebook (`build-pruefen.bat`, 17.12.2026) ohne Fehler: alle 41 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 266 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien.

## Nachtrag 17.12.2026 (33): Fernnachlauf der regularisierten Strömung (`BADE/RegularizedFarWake.lean`, kein `sorry`)

Anlass: erste in ε gleichmäßige Schranke aus L1a, die wirklich bewiesen ist (Vorschlag A nach der Zerlegung in Nachtrag 32).

Benannte Voraussetzung (nicht bewiesen): `FarWakeProfile g H₀ R ψE Φ rw`. Weit stromab ist die Strömung parallel, ψ(x, r) → Φ(r), mit Axialgeschwindigkeit u = Φ′(r)/r > 0 im Nachlauf, Druck gleich dem Umgebungsdruck 0 und Bernoulli u²/2 = H(Φ(r)), außerhalb des Nachlaufradius rw die Einheitsströmung; H₀ = 1/2 ist die Normierung stromauf (Geschwindigkeit 1, Druck 0). `FarWakeBernoulli g H₀ R ψ ψE`: ψ konvergiert gegen ein solches Profil. Prüfung der Skizze am Code: Mit `headOf` und H₀ = 1/2 ergibt sich genau u² = 1 − (8/9)·g(R(Φ(r))); die Skizze des Koordinators stimmte in der Normierung.

Bewiesen, für jedes Lastprofil g, also gleichmäßig in ε:

- `FarWakeProfile.farSpeed_sq`, `third_le_farSpeed`, `farSpeed_le_one`, `farSpeed_outer`: das Profil, 1/3 ≤ u ≤ 1 im Nachlauf, u = 1 außerhalb.
- `FarWakeProfile.wakeRadius_sq_bounds`: Massenerhaltung, 2 ψE ≤ rw² ≤ 6 ψE (Vergleich von Φ mit r²/6 und r²/2 über das Monotonieprinzip, Hilfslemmata `quadratic_le_of_deriv_ge`, `le_quadratic_of_deriv_le`).
- `RegularizedBetzFlow.wakeRadius_bounds`, `regularizedFamily_wakeRadius_bounds`: mit S4 (c ≤ ψE ≤ Cψ) gilt 2c ≤ rw² ≤ 6 Cψ, unabhängig von ε. `FarWakeProfile.radius_unique`, `RegularizedBetzFlow.farWake_radius_bounds`: der Radius im Feld `far_wake` von `RegularizedBetzFlow` ist der des Bernoulli-Profils. Damit ist der Teil des Fernfelds, der in Nachtrag 32 als „nicht Teil von S4“ vermerkt war, für den Nachlaufradius aus S4 und der Bernoulli-Voraussetzung gewonnen.
- `FarWakeProfile.flux_le_of_crossing_le`: Haben alle Stromlinien in (0, r₁) die Scheibe innerhalb ρ₁ durchquert, so gilt 2 Φ(r₁) ≤ U(ρ₁)·r₁² mit U(ρ₁) = √(1 − (8/9) g(ρ₁)) (`speedOf`).
- Grenzwert ε → 0 für g_ε = `expLoad ε`: `speedOf_expLoad_tendsto`, `farSpeed_tendsto_third` (auf Stromlinien, die die Scheibe innerhalb eines festen ρ₁ < 1 durchquert haben, u_ε → 1/3; mit `farSpeed_outer` das Betz-Profil 1/3 innen, 1 außen); `wakeRadius_limit_ge`, `wakeRadius_limit_le`, `wakeRadius_limit_betz` (aus rw_ε → rw₀, ψE_ε → ψE₀ und Fluss innerhalb ρ₁ → ψ₁ folgt 6 ψ₁ ≤ rw₀² ≤ 6 ψE₀; verschwindet der Fluss durch den Kreisring ρ₁ < r < 1 der Scheibe im Grenzwert, so rw₀² = 6 ψE₀, für Betz ψE₀ = 1/3, rw₀ = √2).

Einordnung: Bewiesen sind Aussagen über ein angenommenes Fernfeld; dass die regularisierte Strömung ein solches Fernfeld hat, gehört zu L1a und bleibt Voraussetzung. Nicht bewiesen ist, dass der Fluss durch den äußeren Kreisring der Scheibe für ε → 0 verschwindet; ohne das gibt der Grenzwert nur 6 ψ₁ ≤ rw₀² ≤ 6 ψE₀. L1a, L1b-i, L1b-ii und L2–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 42 Module, 284 Einträge in `Axioms.lean`. Version 0.16.0: `CITATION.cff` trägt die Version 0.16.0 und erwähnt `RegularizedFarWake`; das Release v0.16.0 wird erst nach dem Zusammenführen mit `main` angelegt. Build: Auf dem Notebook (`build-pruefen.bat`, 17.12.2026) ohne Fehler: alle 42 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 284 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien. GitHub-CI auf dem Zweig grün.

## Nachtrag 17.12.2026 (34): Die Grenz-Wirbelstärke sitzt auf ψ = ψE (`BADE/VorticitySupportLimit.lean`, kein `sorry`)

Anlass: Vorschlag B nach der Zerlegung in Nachtrag 32, L1b-i auf Kompaktheit zurückführen.

Korrektur der Skizze: Dass die Wirbelstärke für jedes ε exakt in {ψE − δ_ε ≤ ψ ≤ ψE} liegt, gilt für g_ε nicht; die Dichte r² H′(ψ) ist im ganzen Nachlauf positiv, wenn auch fern der Randstromlinie exponentiell klein. Die Voraussetzung ist deshalb, dass die Masse außerhalb der Schicht {x ≥ 0, |ψₙ − ψEₙ| ≤ δₙ} auf jedem Kompaktum gegen 0 geht (`LayerConcentration`); exakter Träger ist der Spezialfall `layerConcentration_of_support`.

Bewiesen (reine Maßtheorie, keine Gleichung):

- `measure_off_sheet_eq_zero`: Aus ψₙ → ψ lokal gleichmäßig auf der abgeschlossenen Halbebene, ψEₙ → ψE, δₙ → 0, `LayerConcentration` und vager Konvergenz μₙ → μ (Test mit stetigen Funktionen mit kompaktem Träger, `VagueTendsto`) folgt μ({x ≥ 0, r ≥ 0, ψ = ψE}ᶜ) = 0. Beweis: Um jeden Punkt außerhalb der Niveaumenge trifft eine Kugel für große n keine Schicht (`eventually_ball_disjoint_layer`), mit einer Hutfunktion (`bump`, `integral_bump_le`, `measureReal_le_integral_bump`) ist das Grenzmaß dort 0, dann `measure_null_of_locally_null` aus Mathlib.
- `weakStokes_zero_off_sheet`, `isOpen_offSheet`: Ist L ψ = r ν schwach (`WeakStokes`, mit dem formal adjungierten Operator `stokesLAdj`) und ν außerhalb der Niveaumenge null, so ist ψ auf der offenen Menge {r > 0} ohne {x ≥ 0, ψ = ψE} schwach L-harmonisch.
- `openSheetCompactness_of_vorticity`: K ∧ C ∧ W ⊢ L1b-i; `BADE_of_regularized_vorticity`: der Reduktionssatz mit L1b-i ersetzt durch K, C, W.

Benannte Aussagen (nicht bewiesen):

- **K** `OpenVorticityCompactness gfam`: eine Folge εₙ → 0 mit lokal gleichmäßiger Konvergenz, vager Konvergenz der Wirbelstärkemaße `vortMeasure` (Dichte L ψ / r) gegen ein lokal endliches ν, schwacher Gleichung L ψ = r ν für den Grenzwert und Zuströmung mit Geschwindigkeit 1. Das ist die eigentliche Kompaktheit; der Übergang der schwachen Gleichung zum Grenzwert und das gleichmäßige Verhalten stromauf sind darin enthalten.
- **C** `OpenLayerConcentration gfam`: längs jeder Folge εₙ → 0 konzentriert sich die Wirbelstärke an der Randstromlinie. Braucht Kontrolle der Umkehrung R der Spur nahe ψE gleichmäßig in ε.
- **W** `StokesWeylLemma`: Eine stetige schwache Lösung von L ψ = 0 auf einer offenen Teilmenge der offenen Halbebene ist dort C² und klassische Lösung. Das ist Standard (L ist abseits der Achse elliptisch mit glatten Koeffizienten), aber nicht formalisiert; `Weyl.lean` beweist den Fall des Laplace-Operators.

Einordnung: L1b-i ist damit auf K, C und W zurückgeführt; der maßtheoretische Teil (Träger des Grenzmaßes) ist bewiesen. L1a, L1b-ii und L2–L4 sind unverändert. Die BADE-Vermutung bleibt unbewiesen.

Stand: 43 Module, 294 Einträge in `Axioms.lean`. Version 0.17.0: `CITATION.cff` trägt die Version 0.17.0 und erwähnt `VorticitySupportLimit`; das Release v0.17.0 wird erst nach dem Zusammenführen mit `main` angelegt. Build: Auf dem Notebook (`build-pruefen.bat`, 17.12.2026) ohne Fehler: alle 43 Module EXIT 0, BUILD_EXIT=0, AXIOMS_EXIT=0, 294 Einträge, alle nur mit `propext`, `Classical.choice`, `Quot.sound`; `sorry` nur in den drei Statement-Dateien. GitHub-CI auf dem Zweig grün.
