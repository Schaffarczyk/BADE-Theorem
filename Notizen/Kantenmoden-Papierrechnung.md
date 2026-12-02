# Kantenmoden um den Schmidt–Sparenberg-Zustand – Papierrechnung (30.11.2026)

Status (Stand 30.11.2026 abends): Papierrechnung mit numerischer Nullstellensuche (`symbol.py`). Die Linearisierung ist numerisch gegen die nichtlinearen Bedingungen kontrolliert (`check_linearisation.py`, Abschnitt „Kontrolle“). Das lineare System und die Aussage „keine neutralen Moden“ sind in Lean formalisiert (`BADE/NeutralModes.lean`, `no_neutral_modes`). **Nicht formalisiert:** die Herleitung des linearen Systems aus dem nichtlinearen Problem.

## Frage

`spiral_rigidity` setzt die Schicht exakt als logarithmische Spirale voraus. Ist die Schichtform durch Tangentialbedingung und konstanten Bernoulli-Sprung erzwungen?

## Antwort in drei Teilen

1. **Lokal an einem Bogen: nein.** Zu jedem analytischen Schichtbogen abseits der Kante gibt es lokal Lösungen: Man wählt auf der Außenseite eine harmonische Stromfunktion mit ψ = 0 auf dem Bogen und beliebiger Normalableitung g⁺ > λ und löst auf der anderen Seite das Cauchy-Problem mit ψ = 0, Normalableitung √(g⁺² − λ²). Die Form kann also nur durch das globale Problem um die Kante festgelegt sein (beide Schichtseiten gehören zum selben Fluidgebiet).

2. **Global, linearisiert: ja.** Um den Schmidt–Sparenberg-Zustand gibt es keine neutralen Störmoden. Er ist unter den skalenfreien Lösungen mit beschränkter Geschwindigkeit linear isoliert, auch gegenüber log-periodischen Verformungen der Schicht.

3. **Global, nichtlinear: offen.**

## Ansatz

Das Fluidgebiet (Ebene ohne Schicht) wird durch das komplexe Potential w = φ + iψ konform auf die obere Halbebene abgebildet: Außenseite der Schicht = positive reelle Achse, Nachlaufseite = negative reelle Achse, Kante = 0. Für Schmidt–Sparenberg ist das exakt so (w = K e^z im Streifen 0 < Im z < π).

Unbekannte: ω(w) = ln(dw/dζ) = ln q − iϑ, holomorph in der Halbebene, und die Verheftung σ: ℝ₊ → ℝ₋, die die beiden Randpunkte desselben Schichtpunkts einander zuordnet, ζ(φ) = ζ(σ(φ)).

Bedingungen auf dem Rand (aus ζ' = e^(−ω) und der Ableitung der Verheftung):

- Richtung: Im ω(φ) − Im ω(σ(φ)) = π (Geschwindigkeiten der beiden Seiten antiparallel)
- Verheftung: |σ'(φ)| = q⁻/q⁺
- Bernoulli: q⁺² − q⁻² = λ²

Grundzustand: q⁺ = V, σ(φ) = −e^(−π) φ, ω₀ = ln V + i ln w.

## Linearisierung

Mit w = e^τ, τ = t + iα (Streifen 0 < α < π) und q⁺ = V(1 + ε η(t)):

- unten: Re ω₁(t) = η(t)
- oben: Re ω₁(t − π + iπ) = e^(2π) η(t)
- Verheftung T(t) = t − π + ε τ₁(t): τ₁ + τ₁' = (e^(2π) − 1) η
- Richtung: Im ω₁(t) − Im ω₁(t − π + iπ) = τ₁(t)

Der Grundzustand ist translationsinvariant in t (Skaleninvarianz), also Moden ∝ e^(κt) = φ^κ. Für κ = ik gibt der Ansatz ω₁ = A e^(ikτ) + B e^(−ikτ) ein homogenes 2×2-System für A und B̄; seine Determinante ist bis auf einen nullstellenfreien Faktor (und für komplexe κ analytisch fortgesetzt)

    F(κ) = (1 + κ) [ (1 + g) cos πκ − e^(−πκ) − g e^(πκ) ] − (g − 1) sin πκ,    g = e^(2π).

## Ergebnisse

**Keine neutralen Moden.** Auf der imaginären Achse κ = ik ist

    Re F(ik) = (1 + g)(cosh πk − cos πk) + k (g − 1) sin πk.

Wegen cosh x ≥ 1 + x²/2 und cos x ≤ 1 ist cosh πk − cos πk ≥ π²k²/2; außerdem |k sin πk| ≤ π k². Also Re F(ik) ≥ π k² [ (π/2)(1 + g) − (g − 1) ] > 0 für k ≠ 0. Numerisch: min Re F(ik)/k² ≈ 6253 auf 0 < k ≤ 20.

**Nullstellen (numerisch, |Re κ| ≤ 6, |Im κ| ≤ 10):**

| κ | Bedeutung |
|---|---|
| 0 | Symmetrie: Drehung (= Streckung) des ganzen Bildes |
| −1 | Verschiebung des Potentialnullpunkts (an der Kante singulär) |
| −2, −1 ± i | an der Kante singulär |
| 0,7867 ± 1,0536 i | **führende Korrektur nahe der Kante** |
| 1,8238 ± 2,0911 i | nächste Korrektur |
| 2,8426 ± 3,1007 i; 3,8533 ± 4,1045 i; … | höhere Korrekturen |

Die Nullstellen liegen symmetrisch zu κ ↦ −2 − κ̄.

**Deutung.** Auf der Außenseite der Schicht ist φ = √2 V ρ (`ssPot_sheet`). Moden mit Re κ > 0 klingen zur Kante hin ab. Die globale Strömung sollte sich dem Spiralzustand also algebraisch nähern:

    Abweichung ∝ ρ^0,787 · cos(1,054 ln ρ + Phase).

Das wären die Exponenten der inneren Entwicklung für eine „matched asymptotic solution“ an der Kante (Abschnitt 6.3 / Open problem 9 des BoCoScha-Papers).

## Kontrolle gegen die nichtlinearen Bedingungen (`check_linearisation.py`)

Für ω = ω₀ + ε ω₁ mit einer behaupteten Eigenmode werden die nichtlinearen Bedingungen direkt geprüft: (i) die Bilder der positiven und der negativen reellen w-Achse sind dieselbe Kurve (Normalabstand zum nächsten Punkt der anderen Kurve, ohne Benutzung der linearisierten Verheftung), (ii) dort gilt q⁺² − q⁻² = λ². Für eine echte Eigenmode müssen beide Residuen wie ε² skalieren, sonst wie ε.

| Fall | Kurvenabstand ε = 10⁻², 10⁻³, 10⁻⁴ | Bernoulli-Residuum | Skalierung |
|---|---|---|---|
| Eigenmode κ₁ = 0,7867 + 1,0536 i | 4,5·10⁻⁶; 4,5·10⁻⁸; 4,5·10⁻¹⁰ | 4,2·10⁻⁷; 4,2·10⁻⁹; 4,1·10⁻¹¹ | ε², ε² |
| Eigenmode κ₂ = 1,8238 + 2,0911 i | 2,4·10⁻⁶; 2,4·10⁻⁸; 2,5·10⁻¹⁰ | 1,5·10⁻⁸; 1,5·10⁻¹⁰; 1,5·10⁻¹² | ε², ε² |
| κ₁ mit falschem Eigenvektor | 9,5·10⁻⁴; 9,5·10⁻⁵; 9,5·10⁻⁶ | 1,3·10⁻³; 1,3·10⁻⁴; 1,3·10⁻⁵ | ε, ε |
| falscher Exponent 0,6 + 0,8 i | 7,7·10⁻³; 7,6·10⁻⁴; 7,6·10⁻⁵ | (Bernoulli per Konstruktion erfüllt) | ε |
| falscher Exponent 1,0 + 1,0 i | 2,2·10⁻³; 2,2·10⁻⁴; 2,2·10⁻⁵ | (Bernoulli per Konstruktion erfüllt) | ε |

Numerischer Untergrund (ε = 0): 9·10⁻¹².

Die Kontrolle bestätigt die lineare Algebra und die Exponenten gegenüber der nichtlinearen Formulierung in der w-Halbebene. Sie prüft nicht die Annahme dieser Formulierung selbst (konforme Abbildung auf die Halbebene) und nicht die Effekte der Rotationssymmetrie.

## Plausibilitätsproben

- κ = 0 ist Nullstelle: entspricht der bekannten Symmetrie (Drehung/Streckung).
- κ = −1 ist Nullstelle: entspricht der Umparametrisierung w ↦ w + c.

## Vorbehalte

- Die Linearisierung ist von Hand hergeleitet; kontrolliert ist sie über die beiden Proben und die numerische Prüfung oben, nicht durch einen formalen Beweis.
- Annahme: w bildet das Fluidgebiet konform auf die Halbebene ab (keine inneren Staupunkte, ψ > 0 im Gebiet).
- Ebenes, skalenfreies Problem; die Rotationssymmetrie-Terme der globalen Strömung liefern zusätzliche erzwungene Korrekturen (vermutlich ganzzahlige Potenzen von ρ, ggf. mit ln ρ), die hier nicht enthalten sind.
- Linear isoliert heißt nicht eindeutig: weit entfernte andere Lösungen sind nicht ausgeschlossen.
