# A four-step check with zero azimuthal current

[Original question](https://github.com/SmileiPIC/Smilei/issues/642#issuecomment-6621878990) · [Source fold](https://github.com/SmileiPIC/Smilei/blob/1b017c92ca580146cfa3e3fa53353f03b617bfb6/src/Projector/ProjectorAM2Order.cpp#L378-L431) · [Exact Lean statement](Modal/Meridian.lean) · [Small Python check](tests/rectangle.py)

Use unit spacings and the node $(4,1)$. Work at azimuth zero throughout, so both endpoint phases and the half-step phase are one. Normalize the continuity equation by multiplying by $r_j\Delta t$ and dividing by twice `charge_weight`, as in the positive-mode test in the paper.

For a centered quadratic particle shape $S$, the axial weight is $X=S(x-4)$. The negative ring has weight $Y_-=S(1+r)$. On this path $Y_-=\max(1/2-r,0)^2/2$. Its two values are $1/32$ and zero.

At each signed ring the longitudinal and radial face differences in storage order are $-\Delta X\,\bar Y$ and $-\bar X\,\Delta Y$. Their sum cancels the difference of $XY$. The radial faces exchange order upon reflection. With coefficient $a$ for reflected scalar and longitudinal terms, and $b$ for reflected radial faces, the folded remainder is $(a+b)\bar X\Delta Y_-$. The scalar projector uses $a=b=-1$ for the positive modes under study.

| Start | End | Normalized remainder |
| --- | --- | ---: |
| $(4,1/4)$ | $(4,5/8)$ | $3/64$ |
| $(4,5/8)$ | $(17/4,5/8)$ | $0$ |
| $(17/4,5/8)$ | $(17/4,1/4)$ | $-11/256$ |
| $(17/4,1/4)$ | $(4,1/4)$ | $0$ |

The sum is $1/256$. Any single-valued function of the particle position contributes a telescoping difference on the four edges. Reversing the path changes the sign. Replacing $b$ by $-a$ cancels this particular cycle. A change to the projector would also have to satisfy the other modal and axis conditions.

Run `python -B tests/rectangle.py` from this directory. It uses only exact rational arithmetic from the Python standard library. For the independent C++ checks and their limitations see the [study README](README.md#reproduce-the-method-tests). The numerical result is recorded as `meridian_sum` in [the test record](tests/result.json).
