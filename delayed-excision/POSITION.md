# What delayed measurements can guarantee

[Paper](paper/main.pdf) · [Formal strategy](Excision/Strategy.lean) · [Prior work](PRIOR-WORK.md) · [Simulation checks](tests/README.md)

Reviewed on 1 January 2027. This study is a theoretical benchmark for spherical excision with delayed observations. Its central question is a robust scheduling problem.

## What the upstream project and literature already address

The [SpECTRE issue](https://github.com/sxs-collaboration/spectre/issues/6928) identifies the timescale concern. [PR 7100](https://github.com/sxs-collaboration/spectre/pull/7100) proposes a change to the relative-gap control. Neither that diagnosis nor the suggested control change originated in this work.

[Hemberger et al.](https://arxiv.org/abs/1211.6079) and [Scheel et al.](https://arxiv.org/abs/1412.1803) give the dynamical excision and timescale framework. [Asynchronous horizon tracking](https://arxiv.org/abs/2508.08408) is closely related computationally. The [intermittent sensing literature](https://arxiv.org/abs/2303.15598) and [strategic observation games](https://arxiv.org/abs/2102.05469) address related scheduling decisions with different dynamics or costs.

A particularly close control comparison is [robust self-triggered control via reachability](https://doi.org/10.1016/j.automatica.2019.06.015). It treats constrained uncertain dynamics and, for a deterministic specialization, minimizes the number of samples on a discrete finite horizon. The result here has continuous-time geometric constraints, a delayed observation of a moving horizon and a worst-case guarantee over admissible growth histories. In particular, minimizing samples in the deterministic problem does not supply the necessity argument against adaptive schedules in this model.

An earlier [spherical excision scheme](https://arxiv.org/pdf/1306.5976#page=6) studies constrained evolution with an excision surface at a fixed coordinate radius. The model here asks a different question about limited information. Each reported radius has an age, only a finite number of commands can be issued, and an adverse continuation may attain the maximum permitted growth.

## What remains after comparison

Fix the admissible growth of a Vaidya mass, the age of a report, the number of commands, the speed bound and a minimum hold duration, with an exception for the last hold. The objective is to keep the cut between two prescribed fractions of the evolving radius for every admissible history. The [realizability result](Excision/Vaidya.lean) ties the uncertainty class to the spherical model. The [optimality statement](Excision/Physical.lean) covers adaptive choices of future observations. A calendar fixed at the outset attains the worst-case duration with commands updated from the reports. The second result concerns [earliest threshold contact](Excision/Threshold.lean) under a small-error constraint.

A search across excision, delayed observation, safety, finite-sensing pursuit and monotone tracking did not locate this exact guarantee. A general reachability theorem may supply an alternative proof. The assumptions exclude information available from a full metric evolution between observations.

## Why this does not explain the reported failure

The [diagnostic test](Excision/Diagnose.lean) and [plot extraction](tests/attachment.py) are important negative evidence. The reported error eventually grows above the small-error threshold, so the slow-drift construction cannot be used as a causal explanation of those runs. The isolated branch measurements also say nothing about how frequently the complete simulation accepts a suggested timescale. No binary evolution was run.
