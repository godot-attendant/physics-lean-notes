"""Compile a stand-alone driver for the three pinned Smilei definitions."""
from pathlib import Path
import argparse
import hashlib
import subprocess
import sys

PINS = {
    '9ed6c0f60f1172a6841e5a7707e855da10ef0a11': '563c229a310174eadfa47fe102d9a6fe85756e37',
    'cbd22e26b65128dad9156622a6712e958f857218': '1b017c92ca580146cfa3e3fa53353f03b617bfb6',
}


def prepare(path, solver):
    data = path.read_bytes().replace(b'\r\n', b'\n')
    blob = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
    if blob not in PINS:
        raise ValueError(f'Expected a pinned ProjectorAM2Order.cpp. Found blob {blob}')
    print(f'{PINS[blob]}  {blob}', flush=True)
    source = data.decode('utf-8')
    template = Path(__file__).with_name('shim.cpp.in').read_text(encoding='utf-8')
    declarations, definitions = [], []
    for name in ['currents', 'apply_axisBC']:
        start = source.index(f'void ProjectorAM2Order::{name}(')
        stop = source.index('\n}', start) + 2
        body = source[start:stop]
        assert body.count('{') == body.count('}')
        declarations.append(body[:body.index('{')].replace('ProjectorAM2Order::', '').strip() + ';')
        definitions.append(body)
    data = solver.read_bytes().replace(b'\r\n', b'\n')
    blob = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
    if blob != '1e78a85ce87765798efeb648c3e9e79469f7955b':
        raise ValueError(f'Expected the pinned MA_SolverAM_norm.cpp. Found blob {blob}')
    source = data.decode('utf-8')
    start = source.index('void MA_SolverAM_norm::operator()')
    stop = source.index('\n}', start) + 2
    definitions.append(source[start:stop])
    return template.replace('/* DECLARATIONS */', '\n'.join(declarations)).replace(
        '/* DEFINITIONS */', '\n'.join(definitions))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('solver', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--cxx', default='c++', help='C++ compiler or path to zig')
    args = parser.parse_args()
    out = args.output.resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    cpp = out.with_suffix('.cpp')
    if {cpp, out} & {args.source.resolve(), args.solver.resolve()}:
        sys.exit('Use another name for the driver.')
    cpp.write_text(prepare(args.source, args.solver), encoding='utf-8', newline='\n')
    compiler = [args.cxx]
    if Path(args.cxx).stem.lower() == 'zig':
        compiler += ['c++']
    subprocess.run([*compiler, '-std=c++17', '-O1', '-ffp-contract=off',
                    str(cpp), '-o', str(out)], check=True)


if __name__ == '__main__':
    main()
