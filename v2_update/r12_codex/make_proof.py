"""Batch each uncovered word of the kernel under a specific covering centre."""
import json,sys
from pathlib import Path
from construct import word
import subprocess as sp
def dist(w,x):
    return sum(i!=j for i,j in zip(w,x,strict=True))
def literal(s):
    return '⟨'+', '.join(s)+'⟩'
def words(L):
    return '[\n    '+',\n    '.join(map(literal,L))+'\n  ]' if L else '[]'
def main():
    W=json.loads(next(Path('records').glob('covering-*.json')).read_text())['seeds']
    C=sorted(word(j*78125) for j in range(125))
    proc=sp.run(['scratch/verify_full'],input='\n'.join(C)+'\n',text=True,capture_output=True)
    assert proc.returncode==2
    H=json.loads(proc.stdout)['holes']
    assert len(H)==1000
    P=sorted(set(W)-set(C))
    groups={y:[] for y in P}
    for x in H:
        y=min(P,key=lambda y:dist(y,x))
        assert dist(y,x)<=5
        groups[y].append(x)
    names=['x'+str(i) for i in range(10)]
    score=' +\n    '.join('(if x.'+i+' == y.'+i+' then 0 else 1)' for i in names)
    parts=[]
    for j,y in enumerate(P):
        assert groups[y]
        parts.append(f'def part{j} : Word × List Word := ({literal(y)}, {words(groups[y])})\n')
        parts.append(f'theorem ok{j} : part{j}.2.all (within part{j}.1) = true := by decide\n')
    f=Path('Cover.lean')
    f.write_text('''import Init
/- Explicit non-linear patch. Every one of the 1000 listed words comes
   with a centre whose Hamming distance is checked by the kernel. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Cover
structure Word where
  '''+'\n  '.join(i+' : Nat' for i in names)+'''

def distance (x y : Word) : Nat :=
    '''+score+'''

def within (x y : Word) : Bool := decide (distance x y ≤ 5)

def core : List Word := '''+words(C)+'\n\n'+'\n'.join(parts)+'''
def table : List (Word × List Word) :=
  ['''+', '.join('part'+str(i) for i in range(len(P)))+''']
def residual := table.flatMap Prod.snd
def patch := table.map Prod.fst
def code := core ++ patch

theorem sizes : residual.length = 1000 ∧ code.length = '''+str(len(W))+''' := by decide

theorem check : table.all (fun p => p.2.all (within p.1)) = true := by
  simp only [table, List.all_cons, List.all_nil, '''+', '.join('ok'+str(i) for i in range(len(P)))+''', Bool.and_self]

def reaches (s : List Word) (x : Word) := ∃ c ∈ s, distance c x ≤ 5

theorem patch_covers (x : Word) (hx : x ∈ residual) : reaches patch x := by
  obtain ⟨p, hp, hy⟩ := List.mem_flatMap.mp hx
  have h := List.all_eq_true.mp check p hp
  have w : within p.1 x = true := List.all_eq_true.mp h x hy
  exact ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, of_decide_eq_true w⟩

theorem assemble (x : Word) (h : reaches core x ∨ x ∈ residual) : reaches code x := by
  rcases h with h | h
  · obtain ⟨c, hc, hd⟩ := h
    exact ⟨c, List.mem_append.mpr (.inl hc), hd⟩
  · obtain ⟨c, hc, hd⟩ := patch_covers x h
    exact ⟨c, List.mem_append.mpr (.inr hc), hd⟩

#print axioms Cover.sizes
#print axioms Cover.patch_covers
#print axioms Cover.assemble
end Cover
''')
    print('words',len(W),'holes',len(H),'batch sizes',list(map(len,groups.values())))
if __name__=='__main__':main()
