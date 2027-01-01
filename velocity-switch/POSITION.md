# Positive definiteness under a change of angular cutoff

[Paper](paper/main.pdf) · [Worked example](README.md#result-in-one-minute) · [Exact certificate](Sky/Certificate.lean) · [Prior work](SEARCH.md)

Reviewed on 1 January 2027. This is a mathematical stress test of a published approximation.

## What was already in the literature

[Huterer and collaborators](https://arxiv.org/pdf/1611.09862#page=7) describe the angular rule with cutoffs 20 and 200 at cosine 0.95. [The CCL discussion](https://github.com/LSSTDESC/CCL/issues/429#issuecomment-411493618) also mentions this type of calculation. The fact that a pointwise change can break positive definiteness follows in many settings from [kernel regularity](https://arxiv.org/abs/1802.07092), [spherical positive definiteness](https://arxiv.org/abs/1111.7077) and [thresholding theory](https://arxiv.org/abs/1108.3325). Recent [finite-rank completion work](https://dergipark.org.tr/en/pub/cma/article/1942507) provides additional context for the rigidity question.

Work on [estimating redshift-space momentum power](https://arxiv.org/abs/1906.02875) uses peculiar-velocity samples and studies power-spectrum multipoles and survey weights. A cutoff in that estimator has a different mathematical role from a pair-dependent rule in a finite covariance matrix. The sign test here concerns the latter.

## What remains specific to the result

The four directions admit **one explicit contrast** that removes the constant and all three Cartesian bulk-flow components. With the specified cutoff and radial derivative weights the variance is provably below −0.0219 at unit spectral weight and `kχ = 28`. The paper quantifies clustering amplification and [a local repair](Sky/Repair.lean). It also gives an [explicit finite witness bound](Sky/Rigidity.lean) for modifying a zonal polynomial away from the diagonal while preserving it nearby.

A search for switch-dependent multipole truncation, negative covariance eigenvalues, local polynomial agreement, finite-rank extension and public implementations did not locate the same compensated certificate or finite witness count. The qualitative warning about discontinuity alone is much older.

## A useful negative control

The two [518-object tests](results/catalog.csv) both give positive minimum eigenvalues. The numerical comparison supports a distinction between the existence of a counterexample and how often the effect matters in analysis. Neither a catalog likelihood nor a bias in a parameter estimate was computed. There is no assertion that present CCL or FLIP code uses this switch.
