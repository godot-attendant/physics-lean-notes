# Sources and scope of the stability question

## Discussion first

The starting point was [LAMMPS issue 4892](https://github.com/lammps/lammps/issues/4892), open with 34 replies from five distinct accounts including the original reporter when checked on 31 December 2026 UTC. The latest observed comment was [a request for an update on 21 August](https://github.com/lammps/lammps/issues/4892#issuecomment-5372225762). The development thread includes both an actual integration method and a concrete proposal.

* The [driver description](https://github.com/lammps/lammps/issues/4892#issuecomment-4041091420) discusses rigid-body information, computing the external load and advancing the particle simulation by several steps.
* The [code excerpt](https://github.com/lammps/lammps/issues/4892#issuecomment-4042742124) places the additional force in the final integrator.
* A [maintainer's response](https://github.com/lammps/lammps/issues/4892#issuecomment-4051426313) already flags timing concerns. The [follow-up](https://github.com/lammps/lammps/issues/4892#issuecomment-4061360745) and [callback proposal](https://github.com/lammps/lammps/issues/4892#issuecomment-4076312548) discuss subcycling and a body-level interface.

The time mismatch, the idea of a callback, rigid-body force distribution, and the underlying fluid–particle study all precede this note. The selected question is whether stable frozen orientations suffice when a held drag samples an exported integer-step velocity in a continuing half-kick integrator. The artifact gives an explicit negative example, sharp thresholds in a specified two-mass model, and two corrections with different objectives.

## Exact source sites

The public [application snapshot](https://github.com/vavachan/OpenLB-LAMMPS/tree/29d799064407a7b839c2c0d1ca1cd805e357fddb) has two relevant examples. The [cube driver](https://github.com/vavachan/OpenLB-LAMMPS/blob/29d799064407a7b839c2c0d1ca1cd805e357fddb/applications/CubesHinderedSettling/cube.cpp#L742-L827) attaches the pointers, resets the DEM time step, loops over the fluid load, runs the requested number of steps without repeating setup and reads the body velocities. The [single cuboid](https://github.com/vavachan/OpenLB-LAMMPS/blob/29d799064407a7b839c2c0d1ca1cd805e357fddb/applications/settlingVelocitySingleCuboid/cube.cpp#L786-L872) uses one step. Both are publicly visible texts. The link between snapshots and any production output in the article is unverified.

The [2024-based fork](https://github.com/vavachan/myLAMMPS/tree/1c2288a98611c8baa901134121069d723f7db886) exposes the same custom method. The code below was inspected and the fork was compiled with no solver source changes.

| Function or operation | Site |
| --- | --- |
| Relative ordering of stages | [Verlet loop](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/verlet.cpp#L258-L348) |
| First half increment and drift | [Initial integrator](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L733-L759) |
| Default late refresh and external addition | [Final integrator](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L835-L869) |
| Force and torque reset | [Reduction](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L1002-L1023) |
| Molecule-indexed loads | [Additional body force](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L1100-L1124) |
| Pointer assignment | [External arrays](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L3756-L3760) |
| Rigid velocity readout | [Local compute](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/compute_rigid_local.cpp#L217-L225) |
| Extra frame data for initialization | [Input parsing](https://github.com/vavachan/myLAMMPS/blob/1c2288a98611c8baa901134121069d723f7db886/src/RIGID/fix_rigid_small.cpp#L2647-L2707) |

The official [22 July 2025 Update 4 source](https://github.com/lammps/lammps/tree/611ca3b7f8525ba802373b04f9e3d632d515f7e3) corresponds to the version of the independently installed wheel. Compare the [two velocity updates](https://github.com/lammps/lammps/blob/611ca3b7f8525ba802373b04f9e3d632d515f7e3/src/RIGID/fix_rigid_small.cpp#L675-L800), [array or callback application](https://github.com/lammps/lammps/blob/611ca3b7f8525ba802373b04f9e3d632d515f7e3/src/fix_external.cpp#L143-L180) and [body readout](https://github.com/lammps/lammps/blob/611ca3b7f8525ba802373b04f9e3d632d515f7e3/src/RIGID/compute_rigid_local.cpp#L204-L211). The later [development snapshot](https://github.com/lammps/lammps/blob/5cf3a5fda1a389d8aa91bad5f6abd753a84c89e1/src/RIGID/fix_rigid_small.cpp#L758-L912) also has two half updates. It was inspected only.

The documentation for [external forcing](https://docs.lammps.org/fix_external.html), [timestep order](https://docs.lammps.org/Developer_flow.html), [early and late body forces](https://docs.lammps.org/fix_modify.html) and [continuation semantics](https://docs.lammps.org/run.html) explains the relevant options. The array trial changes only the values passed through an already attached interface. It does not add or remove fixes between runs. A new setup, an intervening constraint, or an integrator with a different force order changes the premise.

## Prior results and search boundaries

The code trail was followed before selecting the precise stability problem. Searches covered public GitHub issue and pull-request records, author repositories, the web, arXiv full text and publisher or institutional records. Search families included the combinations below, with spelling variants and different word orders.

* OpenLB, LAMMPS, Babu, vavachan, `fix rigid/small`, force lag, external torque, subcycling and `Ncall`.
* Velocity Verlet, leapfrog, stale half kick, frozen drag, viscous damping, discrete stability, shadow momentum, hydrodynamic exchange and coupled CFD–DEM.
* Lattice Boltzmann molecular dynamics, dissipative coupling, force splitting, added mass, velocity sampling, momentum accumulation and time-step ratios.
* Time-varying damping, rotating drag tensor, switched symmetric matrices, discrete passivity, haptic rendering, gain sector, inertial iteration, negative extrapolation and circle criterion.
* Balance correction, force extrapolation, prescribed displacement and impulse, minimax peak control, finite-horizon double integrator and weighted median.
* Lean, Lean 4, theorem prover, Verlet, switching and absolute stability in public repositories.

### Close sources

| Source | Relevant overlap and boundary of this note |
| --- | --- |
| Babu et al., [journal version](https://doi.org/10.1016/j.partic.2026.10.024), [preprint](https://arxiv.org/abs/2608.26030), [KIT record](https://publikationen.bibliothek.kit.edu/1000199126) | Section 2.1 of the preprint explicitly describes holding the load over the DEM steps. The paper includes physical validations. We study a reduced drag law and do not claim the coupled simulator or reproduce the reported sedimentation. |
| Blais et al., [Journal of Computational Physics 318](https://doi.org/10.1016/j.jcp.2016.05.008) and [Chaos Laboratory stability calculator](https://www.chaos-lab.ca/utilities/cfd-dem-stability/) | Critical coupling steps and scalar slip stability already have established treatments. Simultaneous explicit exchange gives the scalar factor in the fresh-clock comparison. Our main condition includes the previous half increment and varying axes. |
| Schiller, [operator splitting](https://arxiv.org/abs/1406.2211) | Sections on momentum exchange and multiple time steps give earlier half-update and splitting techniques. The transfer relation used here comes from a particular boundary between continuing runs. |
| Tretyakov and Dünweg, [improved dissipative coupling](https://arxiv.org/abs/1610.02733) | Different fluid update frequencies and momentum redistribution in a stochastic LB–MD model. Their particle coupling force is evaluated on the MD clock. The present law holds the entire vector over a block. |
| Lessard, Recht and Packard, [quadratic constraints](https://arxiv.org/abs/1408.3595), Cyrus and Lessard, [sector-bounded interconnections](https://arxiv.org/abs/1809.08742), Gannot, [frequency-domain analysis](https://arxiv.org/abs/1912.13494) | General stability frameworks can supply the form of a frequency test or a storage search. This paper specializes the transfer relation, constructs the two-gain trajectory and proves the closed constants and zero-cache statements directly. No general absolute-stability method is claimed. |
| [Energy balance errors in co-simulation](https://doi.org/10.1080/13873954.2019.1595667) | Distributing exchange corrections over time has precedents. We impose simultaneous terminal position, integer velocity and cached-load constraints. The moment equations and peak certificate are a small discrete control problem. |

I did not locate the joint result for this continuation model in the sources examined. The public search cannot certify priority. General control or numerical-integration results may subsume parts of the analysis. The exact formula for the inverse-gain boundary, the planar fixed-spectrum examples and the proven cache-reset statements are the parts worth comparing first.

## Measurement boundaries

The controlled fork experiment uses the original C++ force and torque path. The public-package experiment sums equivalent atom forces in a symmetric configuration. Both runs are serial. The setup, branch type, time step, body initialization and load law are explicit. These experiments substitute a deterministic linear resistance and one finite reaction mass for the flow. No hydrodynamic trajectory from the article is imported.

A preliminary long-history test at half-width 80 lost atoms through the fixed boundary. The recorded tests use half-width 4,000 with no pair interactions and keep the same force history, tolerances and time step. Only completed checks enter the recorded tables.

[Project guide](../README.md) · [Detailed paper](../paper/main.pdf) · [Modified solver experiment](../tests/fork/README.md)
