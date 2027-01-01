         DO k = 1, n_wide - 1
            xlo = wide_e(k)
            xhi = MIN(wide_e(k+1), e_hi)
            IF (xlo >= xhi) CYCLE
            IF (xlo < e_newton - radius) THEN
               xhi = MIN(xhi, e_newton - radius)
            ELSE IF (xhi > e_newton + radius) THEN
               xlo = MAX(xlo, e_newton + radius)
            ELSE
               CYCLE
            END IF
            flo = wide_f(k)
            fhi = wide_f(k+1)
            IF (xlo /= wide_e(k)) flo = qp_residual(xlo)
            IF (xhi /= wide_e(k+1)) fhi = qp_residual(xhi)
            CALL refine_root(xlo, xhi, flo, fhi, found_w, e_w, z_w)
            IF (found_w .AND. ABS(e_w-e_newton) > radius .AND. z_w > z_best) THEN
               larger = .TRUE.
               EXIT
            END IF
         END DO
