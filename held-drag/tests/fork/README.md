# Reproduce the body-level experiment

[Back to the study](../../README.md) · [C++ driver](probe.cpp) · [Checker](check.py) · [Reference summary](reference.json)

The original interface is present in [vavachan/myLAMMPS at 1c2288a986](https://github.com/vavachan/myLAMMPS/tree/1c2288a98611c8baa901134121069d723f7db886). This fork identifies itself as 29 August 2024 Update 1. It adds the external arrays and a 32-field input record. Running this driver against a standard LAMMPS build will not exercise the same interface.

Run from the project root. Use a new, local build directory. The download is the publicly accessible source archive. The measured SHA-256 was `3d14cab568b475822b514c3f45aac10e38a0a6962f18f899c1c60ba6128cfbaa`. GitHub may repackage archives. The checker separately compares the Git blob ID of the actual force integrator after normalizing CRLF.

```sh
mkdir -p build/fork
curl -fLsS https://codeload.github.com/vavachan/myLAMMPS/tar.gz/1c2288a98611c8baa901134121069d723f7db886 -o build/fork.tar.gz
tar -xzf build/fork.tar.gz -C build/fork --strip-components=1
cmake -S build/fork/cmake -B build/solver -G Ninja \
  -DCMAKE_BUILD_TYPE=Release -DCMAKE_CXX_STANDARD=17 \
  "-DCMAKE_CXX_FLAGS_RELEASE=-O0 -g0 -DNDEBUG -ffp-contract=off" \
  -DBUILD_OMP=OFF -DBUILD_MPI=OFF -DBUILD_SHARED_LIBS=OFF \
  -DPKG_MOLECULE=ON -DPKG_RIGID=ON -DENABLE_TESTING=OFF \
  -DWITH_GZIP=OFF -DWITH_PNG=OFF -DWITH_JPEG=OFF -DWITH_FFMPEG=OFF
cmake --build build/solver --target lammps --parallel 8
```

For a conventional Linux toolchain the expected serial link command is

```sh
c++ -std=c++17 -O0 -g0 -ffp-contract=off -DLAMMPS_SMALLBIG \
  -Ibuild/fork/src -Ibuild/fork/src/STUBS -Ibuild/fork/src/MOLECULE \
  -Ibuild/fork/src/RIGID -Ibuild/solver/styles tests/fork/probe.cpp \
  build/solver/liblammps.a -ldl -pthread -o build/probe
python tests/fork/check.py build/fork build/probe
```

## Recorded environment

The tested build used Windows x86-64, CMake 3.31.6, Ninja 1.11.1.4 from PyPI, and Zig 0.14.1 in C++ mode. Only the needed archive directories were staged. The LAMMPS sources and CMake scripts were unchanged. The Linux invocation above is provided for portability and was not run here.

When using Zig on Windows, supply the absolute paths for `zig.exe` and `llvm-ar.exe` in `$zig` and `$ar`, respectively. Use forward slashes for CMake variables. The following additional arguments were passed on the initial CMake configuration, alongside the common options above.

```powershell
"-DCMAKE_CXX_COMPILER:STRING=$zig;c++" "-DCMAKE_C_COMPILER:STRING=$zig;cc" "-DCMAKE_AR:FILEPATH=$ar" "-DCMAKE_RANLIB:FILEPATH=:"
```

The commands below give the recorded Windows compile and link options. The build directory may differ.

```powershell
& $zig c++ -std=c++17 -O0 -g0 -ffp-contract=off -DLAMMPS_SMALLBIG -Ibuild/fork/src -Ibuild/fork/src/STUBS -Ibuild/fork/src/MOLECULE -Ibuild/fork/src/RIGID -Ibuild/solver/styles -c tests/fork/probe.cpp -o build/probe.obj
& $zig c++ -O0 -g0 -ffp-contract=off build/probe.obj build/solver/liblammps.a -lwsock32 -lpsapi -o build/probe.exe
python tests/fork/check.py build/fork build/probe.exe
```

The executable reads `state.dat` and `blocks.dat` in a temporary directory created by the Python checker. It uses one molecule with ID 1, a right-handed identity frame and no collisions. The input loads are the total body force and torque. No third-party source or compiled binary is distributed here.

## Observations

* [Prescribed history](history.csv) has a setup row and 2,400 data rows. Mode 0 takes force components in `in1,in2,in3` and torque in `tx,ty,tz`. Each row holds the controls for the indicated number of microsteps. Position, velocity and angular momentum are recorded after the block.
* [Empty cache](cold.csv) and [half-step reconstruction](reconstruct.csv) each have a setup row and 32 data rows. Modes 1 and 2 receive the independent gain entries `Kxx,Kxy,Kyy`. The C++ loop reads the rigid velocity, evaluates the force and updates the fluid velocity. No precomputed body trajectory is injected.
* The Python checker reconstructs the slip, compares each component to the public-package observations in [orbits.csv](../orbits.csv) and checks all three measured files. Floating-point comparisons use the tolerances in the script.

A direct test of torque increments checks laboratory angular momentum only. Changes of orientation, the full lattice solver, contacts and MPI are outside the comparison.
