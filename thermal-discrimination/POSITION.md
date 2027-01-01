# Which part of the channel result is distinctive?

[Paper](paper/main.pdf) · [Proof map](README.md#main-results) · [Earlier search](SEARCH.md) · [Exact numerical target](DUAL.md)

Reviewed on 1 January 2027. This is an independent, AI-assisted working paper. The assessment below is limited to publicly accessible work.

## Where the comparison begins

Weighted qubit discrimination and the usefulness of entangled probes are established topics. The [2008 study of qubit channels](https://doi.org/10.1016/j.physleta.2007.10.054) explicitly introduces prior probabilities. Only the public abstract and indexed portions were accessible for this comparison. Algebraic overlap with the full text remains possible.

[Khabbazi Oskouei, Mancini and Rexiti](https://arxiv.org/abs/2211.15108) analyze when entanglement helps at equal priors. [Sacchi, Rexiti and Mancini](https://arxiv.org/pdf/2607.03757#page=13) study amplitude-damping dynamics, reduce the probe optimization and discuss unequal priors as a possible extension. [Pereira and Pirandola](https://arxiv.org/abs/2009.04783) supply an ordinary damping formula that can be used to check the implementation. [General SDP methods](https://arxiv.org/abs/1207.5726) already let one solve individual instances.

## The narrower claim

Fix a pair of phase-covariant qubit channels and vary the prior. In the free-input single-use experiment, the subset with a **strict** reference advantage has at most three connected components. [The bound](Probe/Three.lean) is attained on [a thermal example](Probe/Bands.lean) and persists on [an explicit perturbation set](Probe/Stable.lean). A separate experiment fixes the mean signal population and permits a [finite classical preparation record](Probe/Record.lean). For a shared bath the [transition](Probe/Transition.lean) depends on the bath population and both coherence factors. The component count can agree even when the winning sets differ.

A search across prior-dependent probe selection, thermal discrimination, energy constraints, finite classical assistance and public quantum-information implementations did not locate this classification. The result would be anticipated by an earlier characterization giving these same regions, even under a different channel parametrization. No priority guarantee follows from the search.

## A small test of the calculation

The [Cirq discussion](https://github.com/quantumlib/Cirq/issues/2183) concerns software and already has a volunteer. The [rational primal and dual witnesses](DUAL.md) give a solver-independent regression value for that discussion. They check normalization and sensitivity to the probe choice. The interval theorem is the research question. The proof starts from explicit finite-dimensional programs. The physical interpretation and numerical software need their own checks.
