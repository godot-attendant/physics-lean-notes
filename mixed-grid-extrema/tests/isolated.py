"""Run the unchanged mixed-node loops and trouble-cell comparison in isolation."""
import argparse
import hashlib
from pathlib import Path
import os
import subprocess
import tempfile

BLOB = "fa3fcce5589e0132e1b150542ce9d9d0075a537e8e16b33b906909fba7f7230b"

HEAD = r"""
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <stdexcept>
#include <vector>
#include <limits>
#include <cassert>
template<unsigned dim> struct Point {
  std::array<double,3> v;
  Point(double x, double y=0, double z=0) : v{x,y,z} {}
  double operator()(unsigned i) const {return v[i];}
};
template<unsigned D> struct Nodes {
  int n; double g;
  unsigned size() const {return n;}
  Point<1> point(int j) const {
    double v = (j==0 ? -g : j==n-1 ? g : 0);
    return Point<1>((1+v)/2);
  }
};
template<unsigned D> struct QGauss: Nodes<D> {
  QGauss(int n):Nodes<D>{n,std::sqrt(n==2 ? 1./3 : 3./5)} {}
};
template<unsigned D> struct QGaussLobatto: Nodes<D> {
  QGaussLobatto(int n):Nodes<D>{n,1.} {}
};
namespace Utilities {
  template<unsigned N> unsigned fixed_power(unsigned x) {
    unsigned t=1;for(unsigned i=0;i<N;++i)t*=x;return t;
  }
}
struct Field {int n; int polynomial_degree(int)const{return n;}};
#define Assert(x,y) assert(x)

template<unsigned dim> void trial(int degree, int mode, double sign){
    Field advection_field{degree};
    int introspection=0;
"""
BODY = r"""
    double g=std::sqrt(degree==1 ? 1./3 : 3./5);
    double K=degree==1 ? 1/g : 7./3;
    auto evaluate=[&](const Point<dim>& point){
      double t=1.;
      for (int i=0;i<dim;i++) {
        double x=2*point(i)-1;
        if (mode==1) t*=1+2*x*(g-x)/(1+g);
        else t*=degree==1 ? x/g : (10./3*x*x-1);
      }
      if (mode!=1) t/=K;
      return (1+sign*(mode==2 ? 1.5 : 1.-1e-9)*t)/2;
    };
    std::vector<double> values;
    for(auto p:quadrature_points) values.push_back(evaluate(p));
    double min_solution_exact_global=0, max_solution_exact_global=1;
    bool flag=false;
    double avg=0.5;
    if(degree==2 && mode==2) avg+=sign*0.75*std::pow(1./9,dim)/K;
    double scale=1.;
"""
TAIL = r"""
              scale=theta;
            }
    assert(flag==(mode==2));
    assert(values.size()==dim*std::pow(degree+1,dim));
    double b=mode==1 ? (1+g/2)/2 : 1.;
    double v=evaluate(Point<dim>(b,b,b));
    double result=avg+scale*(v-avg);
    assert(sign>0 ? result>1.1 : result<-.1);
    for(double u:values) assert(std::abs(avg+scale*(u-avg)-.5)<.5000000001);
    if(mode==1){
        for(unsigned m=0; m<(1u<<dim);m++){
           double w=evaluate(Point<dim>(m&1,(m>>1)&1,(m>>2)&1));
           assert(0<=w && w<=1);
        }
    }
    std::cout<<degree<<","<<dim<<","<<mode<<","<<sign<<","<<values.size()<<","
      <<min_solution_local<<","<<max_solution_local<<","<<flag<<","<<scale<<","<<result<<"\n";
}
int main(){
 std::cout<<std::setprecision(14);
 std::cout<<"degree,dim,mode,sign,samples,min,max,flag,theta,probe\n";
 for(int k:{1,2}) for(int m:{0,1,2}) for(double s:{-1.,1.}){
   if(k==1 && m==1)continue;
   trial<2>(k,m,s);trial<3>(k,m,s);
 }
}
"""


def run():
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("--save", type=Path)
    arg = p.parse_args()
    src = arg.source.read_bytes().replace(b"\r\n", b"\n")
    assert hashlib.sha256(src).hexdigest() == BLOB
    lines = src.decode().splitlines(keepends=True)
    # Input is pinned before inserting the original blocks into the harness.
    loops = "".join(lines[1399:1486])
    test = "".join(lines[1554:1560])
    factor = "".join(lines[1578:1589])
    prog = HEAD+loops+BODY+test+"flag=true;double local_solution_average=avg;\n"+factor+TAIL
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as folder:
        path = Path(folder)
        code = path/"case.cc"
        code.write_text(prog, encoding="utf8")
        exe = path/("check.exe" if os.name == "nt" else "check")
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O1", str(code),
                        "-o", str(exe)], check=True, env=dict(os.environ,TEMP=folder,TMP=folder,TMPDIR=folder))
        data = subprocess.check_output([str(exe)]).replace(b"\r\n", b"\n")
    assert len(data.splitlines()) == 21
    print(data.decode(), end="")
    if arg.save:
        arg.save.parent.mkdir(exist_ok=True, parents=True)
        arg.save.write_bytes(data)


if __name__ == "__main__":
    run()
