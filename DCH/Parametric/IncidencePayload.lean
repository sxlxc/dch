module

public import DCH.Parametric.IncidenceRows
import Mathlib.Tactic

/-! Concrete payload of a single incidence list. The first three fields
encode the next link, previous link and either the owner or head count.
The final three belong to the caller and survive every list edit. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Incidence.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

abbrev Tail := Ref→Fin 3→Word
def ownerWord (d : Sites) (v : Option ℕ) := (v.map (fun u => Word.ptr (d.address (.head u)))).getD .nil
def aux (d : Sites) (m : Fields) : Ref→Word
  | .head u => .scalar (m.count u)
  | .line i => ownerWord d (m.owner i)
def values (d : Sites) (m : Fields) (e : Tail) (b : Ref) : Fin 6→Word :=
  ![.ptr (d.address (m.next b)),.ptr (d.address (m.prev b)),aux d m b,e b 0,e b 1,e b 2]

abbrev Mem := Store 10 6
abbrev Code := Script 10 6

def cutWrites (d : Sites) (m : Fields) (u i : ℕ) : List (Patch 10) :=
  let p := m.prev (.line i)
  let n := m.next (.line i)
  [⟨p,0,.ptr (d.address n),4,5⟩,⟨n,1,.ptr (d.address p),5,4⟩,
   ⟨.line i,2,.nil,0,2⟩,⟨.head u,2,.scalar (m.count u-1 : ℕ),3,8⟩]

def addWrites (d : Sites) (m : Fields) (u i : ℕ) : List (Patch 10) :=
  let z := m.next (.head u)
  [⟨.head u,0,.ptr (d.address (.line i)),1,0⟩,⟨.line i,0,.ptr (d.address z),0,5⟩,
   ⟨z,1,.ptr (d.address (.line i)),5,0⟩,⟨.line i,1,.ptr (d.address (.head u)),0,1⟩,
   ⟨.line i,2,.ptr (d.address (.head u)),0,1⟩,⟨.head u,2,.scalar (m.count u+1 : ℕ),1,8⟩]

theorem cut_values (d : Sites) (m : Fields) (u i : ℕ) (e : Tail) (owned : m.owner i=some u) :
    changes (values d m e) (cutWrites d m u i)=values d (unlink m i).ret e := by
  funext r j
  simp only [cutWrites,changes,List.foldl_cons,List.foldl_nil,changes_at]
  cases r <;> fin_cases j <;> simp [unlink,owned,values,aux,ownerWord,Function.update_apply] <;> split_ifs <;> grind

theorem add_values (d : Sites) (m : Fields) (u i : ℕ) (e : Tail) :
    changes (values d m e) (addWrites d m u i)=values d (prepend m u i).ret e := by
  funext r j
  simp only [addWrites,changes,List.foldl_cons,List.foldl_nil,changes_at]
  cases r <;> fin_cases j <;> simp [prepend,values,aux,ownerWord,Function.update_apply] <;> split_ifs <;> grind

def cutLoad : Code := ops [.read 0 1 4,.read 0 0 5,.read 3 2 6,.assignment (.constant 1 7),.assignment (.arithmetic .sub 6 7 8)]
def cutStore : Code := ops [.write 4 0 5,.write 5 1 4,.write 0 2 2,.write 3 2 8]
def addLoad : Code := ops [.read 1 0 5,.read 1 2 6,.assignment (.constant 1 7),.assignment (.arithmetic .add 6 7 8)]
def addStore : Code := ops [.write 1 0 0,.write 0 0 5,.write 5 1 0,.write 0 1 1,.write 0 2 1,.write 1 2 8]

end DCH.IntervalTree.Incidence.Native
