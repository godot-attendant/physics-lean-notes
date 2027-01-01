module isolated_qp
  use gw_utils_nevanlinna
  use kinds, only: dp
  use physcon, only: evolt
  use stopwatches
  implicit none
  complex(dp), parameter :: gaussi=(0.0_dp,1.0_dp)
  complex(dp), parameter :: z_one=(1.0_dp,0.0_dp), z_zero=(0.0_dp,0.0_dp)
  type exact_rpa_modes_type
    integer :: placeholder
  end type
  type mp_para_env_type
    integer :: placeholder
  end type
contains
  subroutine evaluate_exact_rpa(modes,eval,homo,eta,e,env,sigma,slope)
    type(exact_rpa_modes_type) :: modes
    type(mp_para_env_type), pointer :: env
    real(dp) :: eval(:), eta, e(:),slope(:)
    integer :: homo
    complex(dp) :: sigma(:)
    error stop "Unexpected RPA call"
  end subroutine
