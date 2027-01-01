! Isolation support for CP2K's scalar decision routines.
module mathconstants
  use kinds, only: dp
  implicit none
  real(dp), parameter :: pi=acos(-1.0_dp)
end module
module mathlib
  use kinds, only: dp
  implicit none
contains
  subroutine diag_complex(a,u,e)
    complex(dp) :: a(:,:),u(:,:)
    real(dp) :: e(:)
    error stop "Optional diagnostic was unexpectedly requested"
  end subroutine
end module
module stopwatches
  implicit none
contains
  subroutine timeset(name,handle)
    character(*) :: name
    integer :: handle
    handle=0
  end subroutine
  subroutine timestop(handle)
    integer :: handle
  end subroutine
end module
