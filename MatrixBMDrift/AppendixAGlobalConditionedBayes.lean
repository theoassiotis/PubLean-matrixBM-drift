module
public import MatrixBMDrift.AppendixAGlobalConditionedBayesTensor

/-! # Actual conditioned compact-chart tensor generator means

This module derives random-time Bayes for the physical survival likelihood at
joint compact exits using genuine countable stopping clocks. Local continuity
at chamber prefixes suffices; no global continuity of the collision indicator
is assumed. Deterministic-time Bayes and bounded conditional Fubini transport
the running singular generator integral. Genuine bounded continuous chart
extensions permit these steps without global generator regularity assumptions.

The consumer proves integrability and zero mean of the stopped equation-(50)
compensator for every compact smooth scalar tensor under the actual eternally
conditioned path law. This is a stopped generator mean, not a full history
martingale theorem or identification with the global singular SDE law.
-/
