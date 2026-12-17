@echo off
rem BADE: Build-Pruefung, Modul fuer Modul (immer nur ein Lean-Prozess), je bis zu 3 Versuche.
cd /d "%~dp0"
echo ==== BADE Build-Pruefung (sequentiell) %date% %time% ==== > build-log.txt
lean --version >> build-log.txt 2>&1
for %%M in (SchmidtSparenberg PowerLawUniqueness MomentumTheory Betz Theorem4 ConeReduction EdgeBlowUp ACFFunctional BlowUpExistence EdgeC1 FlowDefs FlowParts Bernoulli Balances StreamTube SelfSimilar StripLemmas SpiralRigidity NeutralModes Topology Conditional EdgeScaling PowerCoefficient Adiabatic AdiabaticPlemelj AdiabaticODE EdgeAttraction GlobalBlowUp BlowUpEquation BlowUpSpiral BlowUpJump Reduction SpeedBound Weyl TransitTime MomentumBalance CounterFlow StagnationPoint SheetStreamline FixedSignOfGammaOnSheet RegularizedLoading RegularizedFarWake VorticitySupportLimit) do call :one %%M
echo ---- lake build (gesamt) ---- >> build-log.txt
echo Gesamt-Build ...
lake build >> build-log.txt 2>&1
echo BUILD_EXIT=%errorlevel% >> build-log.txt
echo ---- Axioms.lean ---- >> build-log.txt
echo Axiome pruefen ...
lake env lean Axioms.lean >> build-log.txt 2>&1
echo AXIOMS_EXIT=%errorlevel% >> build-log.txt
echo ---- Statement.lean (eine sorry-Warnung ist hier richtig) ---- >> build-log.txt
lake env lean BADE\Statement.lean >> build-log.txt 2>&1
echo ---- AdiabaticStatement.lean (zwei sorry-Warnungen sind hier richtig) ---- >> build-log.txt
lake env lean BADE\AdiabaticStatement.lean >> build-log.txt 2>&1
echo ---- JumpStatement.lean (eine sorry-Warnung ist hier richtig) ---- >> build-log.txt
lake env lean BADE\JumpStatement.lean >> build-log.txt 2>&1
echo FERTIG %date% %time% >> build-log.txt
echo.
echo Fertig. Ergebnis steht in build-log.txt
pause
goto :eof

:one
set N=0
:retry
set /a N+=1
echo Baue BADE.%1 (Versuch %N%) ...
echo ---- BADE.%1 Versuch %N% ---- >> build-log.txt
lake build BADE.%1 >> build-log.txt 2>&1
if not errorlevel 1 goto ok
if %N% LSS 3 goto retry
echo EXIT_%1=1 >> build-log.txt
goto :eof
:ok
echo EXIT_%1=0 >> build-log.txt
goto :eof
