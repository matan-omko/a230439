#!/usr/bin/env python3
"""Recompute coefficients [z^0] through [z^39] from both constructions."""
import subprocess
import tempfile
from pathlib import Path
from coarse import enumerate_words

def folded_coefficients():
    source = Path(__file__).with_name("Fold.cpp").read_text()
    # All states on a walk of degree < 40 are retained at K = 40.
    code = source.split("int main()")[0].replace("constexpr int K=60;", "constexpr int K=40;")
    code += r"""
int main() {
    static_assert(K == 40);
    build();
    edges();
    vector<vector<U>> A(K,vector<U>(nodes.size(),0));
    for (int k=0;k<K;++k) {
        // Every zero-weight transition is from inside a run to a ready
        // state or to completion. Evaluate the ready states first.
        for (int pass=0;pass<2;++pass) for (int i=0;i<int(nodes.size());++i) {
            if ((nodes[i].s[0]>0)!=pass) continue;
            W v=0;
            for (auto l:nodes[i].out) {
                if (l.dest==-2) v+=(k==0);
                else if (l.dest>=0 && k>=l.weight) v+=A[k-l.weight][l.dest];
            }
            assert(v<=numeric_limits<U>::max());
            A[k][i]=U(v);
        }
        cout<<A[k][0]<<" ";
    }
}
"""
    with tempfile.TemporaryDirectory() as t:
        src=Path(t)/'Coefficients.cpp'
        exe=Path(t)/'coefficients'
        src.write_text(code)
        subprocess.run(['g++','-std=c++17','-O3',src,'-o',exe],check=True)
        return list(map(int,subprocess.check_output([exe]).split()))

if __name__=="__main__":
    folded=folded_coefficients()
    _, direct=enumerate_words(39)
    if folded!=direct:
        raise ValueError((direct,folded))
    print('Matched all 40 coefficients of M at indices 0 through 39.')
    print(direct)
