// Serial test harness for the author's 2024-based modified solver.
// Each row selects open-loop loads or two-axis linear feedback.
#include "lammps.h"
#include "input.h"
#include "modify.h"
#include "fix.h"
#include "compute.h"
#include "mpi.h"
#include <fstream>
#include <iomanip>
#include <iostream>
#include <string>
#include <exception>
#include <stdexcept>

using namespace LAMMPS_NS;

int run_probe() {
    char program[] = "probe";
    char screen[] = "-screen";
    char log[] = "-log";
    char none[] = "none";
    char* args[] = {program,screen,none,log,none};
    double force[3] = {}, torque[3] = {};
    LAMMPS lmp(5,args,MPI_COMM_WORLD);
    auto input = lmp.input;
    const char *commands[] = {
        "units lj",
        "atom_style molecular",
        "atom_modify map array sort 0 0.0",
        "boundary f f f",
        "region cell block -4000 4000 -4000 4000 -4000 4000",
        "create_box 1 cell",
        "create_atoms 1 single 1 0 1 units box",
        "create_atoms 1 single -1 0 1 units box",
        "create_atoms 1 single 0 1 -1 units box",
        "create_atoms 1 single 0 -1 -1 units box",
        "set group all mol 1",
        "mass 1 0.25",
        "pair_style zero 5.0",
        "pair_coeff * *",
        "neighbor 1.0 nsq",
        "timestep 0.005",
        "fix body all rigid/small molecule infile state.dat",
        "compute stats all rigid/local body x y z vx vy vz angmomx angmomy angmomz",
        "thermo 100000"
    };
    for (auto c : commands) input->one(c);
    auto fix = lmp.modify->get_fix_by_id("body");
    auto stats = lmp.modify->get_compute_by_id("stats");
    if (!fix || !stats) return 3;
    fix->assign_variables(force,torque);
    input->one("run 0");
    std::cout << std::setprecision(17);
    auto show = [&]() {
        stats->compute_local();
        if(stats->size_local_rows != 1) throw std::runtime_error("expected one body");
        std::cout << "observation";
        for (int j=0; j<9; ++j) std::cout << " " << stats->array_local[0][j];
        std::cout << std::endl;
    };
    show();
    int steps, mode;
    double u[2] = {}, y[2] = {};
    constexpr double r=5./11., h=.005;
    std::ifstream seq("blocks.dat");
    if (!seq) return 4;
    while (seq >> steps >> mode) {
        if (steps <= 0 || steps > 128) return 5;
        for (auto& f : force) if (!(seq >> f)) return 6;
        for (auto& t : torque) if (!(seq >> t)) return 7;
        if(mode!=0) {
            if((mode!=1 && mode!=2) || steps!=1) return 8;
            // The three entries are Kxx, Kxy and Kyy. Read back the two velocities.
            double sx = stats->array_local[0][3]-u[0]-(mode==2 ? r*y[0] : 0.);
            double sy = stats->array_local[0][4]-u[1]-(mode==2 ? r*y[1] : 0.);
            y[0] = force[0]*sx + force[1]*sy;
            y[1] = force[1]*sx + force[2]*sy;
            for(int i=0;i<2;++i) {
                force[i] = -2*r*y[i]/h;
                u[i] += (1-2*r)*y[i];
            }
            force[2] = 0.;
        }
        input->one("run " + std::to_string(steps) + " pre no");
        show();
    }
    return 0;
}

int main(int argc, char** argv) {
    MPI_Init(&argc,&argv);
    int rc = 1;
    try {
        rc=run_probe();
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << std::endl;
    }
    MPI_Finalize();
    return rc;
}
