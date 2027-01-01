# Stability under rotating resistance axes

[Paper](paper/main.pdf) · [Conditions](Impulse/Classification.lean) · [Solver checks](tests/fork/README.md) · [Earlier search](evidence/README.md)

Reviewed on 1 January 2027. The motivating [LAMMPS discussion](https://github.com/lammps/lammps/issues/4892) already describes load timing and discusses coupling interfaces. The study asks what an existing stored half impulse permits in a specific two-mass recurrence.

## Closest comparisons

[Babu et al.](https://arxiv.org/abs/2608.26030) describe a coupled fluid and particle system. Explicit exchange has known stability restrictions, including [frozen drag calculations](https://www.chaos-lab.ca/utilities/cfd-dem-stability/) and work on [dissipative coupling](https://arxiv.org/abs/1610.02733). [Integral quadratic constraints](https://arxiv.org/abs/1408.3595) and [sector stability theory](https://laurentlessard.com/public/cdc19_circ.pdf) give general tools for time-varying feedback. A transfer-function criterion or the observation that delay can destabilize a recurrence is insufficient as a research claim here.

## Result retained after comparison

For a continuing half-kick scheme the old impulse is part of the state. The study calculates exact permissible gain ranges for the specified quantifiers, distinguishes boundedness at the boundary from decay for every admissible sequence in the strict regime, and supplies [rotating witnesses](Impulse/Turn.lean) that use the allowed symmetric gains. The [empty-cache case](Impulse/Cold.lean) is important because a generic unstable initial state need not be accessible at startup. The [reconstruction problem](Impulse/Minimax.lean) also retains the last force as a constraint.

The search included discrete absolute stability, rotating gains, half-step storage, subcycling and minimum-peak controls. No source was located giving these explicit recurrence-specific thresholds together with the admissible startup witness. General sector results may give a shorter derivation of parts of the criterion.

The [two builds](tests/fork/README.md) test forces imposed by the reduced model. This study has no basis for a conclusion about the stability of published settling runs or about a full fluid solver. It supplies no upstream patch.
