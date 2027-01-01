# Selection and prior work

Search completed 31 December 2026 UTC. Research notes for review. The search cannot establish universal priority.

## How the question arose

The project was selected first. [Gammapy #7091](https://github.com/gammapy/gammapy/issues/7091) contained 17 comments from four distinct accounts at the check, including a development-call follow-up, timings, [a concrete diff](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7658678454) and [a direct question on resolution](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7738954701). The [final exchange at the check](https://github.com/gammapy/gammapy/issues/7091#issuecomment-7742037346) also discussed spike profiles. An angular refinement proposal is already present. The independent problem is the best inference attainable when angular rays miss an interior and a tracer, cap and density samples are supplied.

The scan included the [line-of-sight refactor](https://github.com/gammapy/gammapy/pull/6980), [central handling](https://github.com/gammapy/gammapy/issues/6769), [impact geometry](https://github.com/gammapy/gammapy/issues/6754), [separate radial convergence request](https://github.com/gammapy/gammapy/issues/7092), source at [a2fba6e83557](https://github.com/gammapy/gammapy/blob/a2fba6e835577559d2fb683651c11763ff2cd86f/gammapy/astro/darkmatter/utils.py), built-in profiles and tests.

## Search tracks

The web and paper-index search covered 52 result groups, including repeated or reformulated queries and follow-up checks as the mathematical problem developed. These are search batches, with substantial overlap among results. The list below describes reusable terms and records the main comparisons. It is not a count of unique publications read in full.

| Search family | Terms and variants |
|---|---|
| Software and angular integration | JFactory, J factor, D factor, Gammapy, CLUMPY, HEALPix, pixel average, solid angle, map convergence, small halo, off-axis, central cusp, radial truncation |
| Stellar and orbital constraints | enclosed mass, local density, asymptotic slope, cusp mass constraint, annihilation luminosity cutoff, plateau density, orbit limits, inner power law, dwarf galaxies |
| Limits on unresolved emission | dark matter profile-independent upper or lower limits, prompt cusp, unresolved luminosity, annihilation boost, density squared, inner mass, phase space cap, Galactic center and satellite profiles |
| Analysis and optimization | reverse Jensen, monotone weighted integral inequalities, function decreasing and power-weighted function increasing, quasi-concavity, moment problem, variance extremizer, majorization, clipped density, likelihood ratio and density bands |
| Sampling and recovery | log-Lipschitz, optimal quadrature, slope constrained envelopes, relative loss, geometric sampling, unknown monotone radial integrals, one crossing and shape-constrained estimation |

## Close results and distinctions

1. [Hall and Gondolo](https://arxiv.org/abs/astro-ph/0602400), especially equations (19) and (20), already treat a mass-constrained central power law with an inner cutoff. The link between mass, cutoff and light is established. The result sought here is the full optimal envelope across variable slopes and a fixed cap.
2. [Navarro et al.](https://arxiv.org/abs/astro-ph/0311231), section 3.4 and figure 4, infer restrictions on the asymptotic slope from local and average density using a slope monotonicity condition. A profile switching from a plateau to slope two to a plateau may violate that condition. This distinction is important for comparing conclusions.
3. [Evans, Sanders and Geringer-Sameth](https://arxiv.org/abs/1604.05599) give analytic J and D factors and discuss distant-source geometry. [Charbonnier et al.](https://arxiv.org/abs/1201.4728) and [Hütten et al.](https://arxiv.org/abs/1806.08639) document CLUMPY methods and integrated pixel products. The present theorem is conditional on measured data and a particular shape class.
4. [Vasiliev](https://arxiv.org/abs/0707.3334), [Delos and White](https://arxiv.org/abs/2209.11237) and [Balaji et al.](https://arxiv.org/abs/2303.12107) discuss physically motivated cusp and spike shapes. A bounded function satisfying slope conditions need not be a viable collisionless equilibrium. Their results should guide physical priors.
5. [Boddy et al.](https://arxiv.org/abs/1802.03826) address photon constraints conditional on astrophysical and particle models. The experiment here starts from radial density data.
6. [Bushell and Carbery](https://files.ele-math.com/articles/mia-04-16.pdf) study reverse integral inequalities for monotone functions. The variable transformation z = x² makes z f(√z) increasing in the weak sense while f(√z) decreases. This motivates comparison with quasi-concavity literature in addition to the physics search.

I did not locate the combination of the exact two-sided region, quantitative remainder, clipped multipoint extension and sharp endpoint sampling threshold for this class. The use of one-crossing, harmonic means, interval arithmetic, convex minimization and ordered mass allocation is standard in many settings. Independent rediscovery of some or all parts remains possible. The Lean package establishes mathematical validity under its hypotheses.
