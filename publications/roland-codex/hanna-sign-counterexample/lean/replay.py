"""Rebuild and independently kernel-check the two auxiliary modules with the pinned inputs."""
import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
SOURCE='815f704e84990c8b8ed7f9ca02e20b85535516403dcfc4ded25d005d9f6bea94'
PREFIX='14d0fc607b64908ba9e9a3dcbc0402bb8b189ef0c6e5dddcc15e50282491a3d9'
def pinned(file,reference):
    data=file.read_bytes()
    if hashlib.sha256(data).hexdigest()!=reference:
        raise ValueError(f'Unexpected SHA-256 for {file.name}')
    return data
def render(coefficients):
    values=coefficients.decode().splitlines()
    if len(values) != 527 or not all(re.fullmatch(r'-?(0|[1-9][0-9]*)',s) for s in values):
        raise ValueError('Expected 527 signed decimal integers')
    blocks=[values[i:i+16] for i in range(0,len(values),16)]
    terms=[f'private def block{i} : Array ℤ := #[{", ".join(block)}]' for i,block in enumerate(blocks)]
    cases='\n'.join(f'  | {i} => block{i}' for i in range(len(blocks)))
    terms.append('private def blockAt : ℕ → Array ℤ\n'+cases+'\n  | _ => #[]')
    return (HERE/'PrefixAudit.lean.in').read_text().replace('__BLOCKS__','\n\n'.join(terms)).replace('__LAST__',values[-1])
def main():
    pa=argparse.ArgumentParser(description=__doc__)
    for name in ['mathlib','lean-bin','statement','coefficients']:
        pa.add_argument('--'+name,type=Path,required=True)
    args=pa.parse_args()
    mathlib=args.mathlib.resolve(); bin_dir=args.lean_bin.resolve()
    if subprocess.check_output(['git','-C',mathlib,'rev-parse','HEAD'],text=True).strip() != MATHLIB:
        raise ValueError('Unexpected Mathlib commit')
    if 'version 4.33.1' not in subprocess.check_output([bin_dir/'lean','--version'],text=True):
        raise ValueError('Expected Lean 4.33.1')
    src=pinned(args.statement,SOURCE); table=pinned(args.coefficients,PREFIX)
    with TemporaryDirectory() as tmp:
        b=Path(tmp);(b/'OMAStatements').mkdir()
        (b/'OMAStatements/S_oeis_a354124.lean').write_bytes(src)
        (b/'Triangular.lean').write_bytes((HERE/'Triangular.lean').read_bytes())
        (b/'PrefixAudit.lean').write_text(render(table))
        env=dict(os.environ,PATH=os.pathsep.join([str(bin_dir),os.environ['PATH']]),LEAN_PATH=str(b))
        def run(command):
            print(' '.join(str(x) for x in command),flush=True)
            subprocess.run(command,cwd=mathlib,env=env,check=True)
        for path in ['OMAStatements/S_oeis_a354124','Triangular','PrefixAudit']:
            flags=[] if '/' in path else ['-DwarningAsError=true']
            run([bin_dir/'lake','env','lean','-t','0',*flags,'-R',b,'-o',b/(path+'.olean'),b/(path+'.lean')])
        run([bin_dir/'lake','env','leanchecker','Triangular','PrefixAudit'])
if __name__=='__main__':main()
