program fit_and_scan
  use isolated_qp
  implicit none
  integer, parameter :: ns=8, nw=3
  real(dp) :: d, w, phase, base, ref, target, pole, amp, eig, sx, guess, corr, aux, zr, zt
  real(dp) :: omega(ns), se(2), residuals(2), other
  complex(dp) :: sample(ns), xp(2), cf(2), sigma
  type(nevanlinna_type) :: fits(nw), plain
  type(nevanlinna_window_grid_type) :: grid
  logical :: flag, found, oflag, ofound
  integer :: run, j, ios
  omega=[0.1_dp,0.25_dp,0.75_dp,2.5_dp,5.0_dp,12.0_dp,25.0_dp,60.0_dp]/evolt
  call nevanlinna_prepare_window_grid(grid, omega)
  do
    read(*,*,iostat=ios) run, base, phase, d, w
    if(ios < 0) exit
    if(ios /= 0) error stop "invalid test input"
    base=base/evolt
    eig=base + phase/evolt
    d=d/evolt
    target=base+d
    pole=base+w*d
    amp=w*(1.0_dp-w)*d**2
    ref=base+(1.0_dp-w)*d
    sx=ref-eig
    sample=amp/(gaussi*omega-pole)
    call nevanlinna_create_windows(fits,grid,sample,.false.,[6,7,8])
    call get_pade_parameters(sample,omega,ns,2,xp,cf)
    do j=0,nw
      if(j /= 0) then
        if(.not. fits(j)%solvable) error stop "fit failed"
        plain=fits(j)
      end if
      call get_sigma_c_newton(corr,eig,sx,eig,0.0_dp,2,xp,cf,0.0_dp, &
         nev=plain,max_step=nevanlinna_qp_newton_max_step)
      guess=ref+corr
      call select_qp_maxz(corr,flag,found,eig,sx,0.0_dp,2,xp,cf,0.0_dp, &
          nevanlinna_qp_maxz_radius,plain,nevanlinna_qp_wide_below,nevanlinna_qp_wide_above)
      se(1)=ref+corr
      other=target-ref
      call select_qp_maxz(other,oflag,ofound,eig,sx,0.0_dp,2,xp,cf,0.0_dp, &
          0.003_dp/evolt,plain,0.0_dp,0.0_dp)
      se(2)=ref+other
      call evaluate_ac_function(plain,se(1),2,xp,cf,sigma)
      residuals(1)=ref+real(sigma,dp)-se(1)
      call evaluate_ac_function(plain,se(2),2,xp,cf,sigma)
      residuals(2)=ref+real(sigma,dp)-se(2)
      call get_z_and_m_value_ac(plain,se(1),2,xp,cf,z_value=zr,m_value=aux)
      call get_z_and_m_value_ac(plain,se(2),2,xp,cf,z_value=zt,m_value=aux)
      write(*,'(5(i0,1x),7(es26.16e3,1x))') run,j,merge(1,0,found),merge(1,0,flag), &
         merge(1,0,ofound),guess*evolt,se*evolt,zr,zt,residuals*evolt
    end do
    plain%solvable=.false.
  end do
end program
