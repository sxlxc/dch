module

public import DCH.Parametric.RegistryLane
import Mathlib.Tactic

/-! Read the opposite owner through its link row. A settled owner exists
exactly when the new actual and canonical descriptors agree. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence Merger.Physical.BridgeCode
open scoped Classical

def selected : Field→Lane | .actual => .actual | .canonical => .canonical
def opposite : Field→Lane | .actual => .canonical | .canonical => .actual

def readOwner (k : Lane) : Code := .seq (ops [.read 10 k.slot 3,.read 3 2 4])
  (.branch (.equal 4 13) .skip (.atom (.read 4 3 4)))
def readState (s : Mem) (c : Directory) (k : Lane) (i : ℕ) (old : Option ℕ) :=
  (s.put 3 (.ptr (c.link k (.line i)))).put 4 (page c old)

theorem owner_exec {s : Mem} {c e state i} (ok : At c e s.heap state) (k : Lane) (line : Ref.line i∈c.nodes.live)
    (ptr : s.reg 10=.ptr (c.nodes.address (.line i))) (zero : s.reg 13=.nil) :
    (readOwner k).exec s=some (readState s c k i ((k.get state).owner i)) := by
  obtain ⟨row,rd,ports⟩ := ok.descriptors _ line
  have link := ok.lanes k _ line
  change s.heap.lookup (c.link k (.line i))=some _ at link
  cases own : (k.get state).owner i with
  | none =>
    simp [readOwner,readState,ops,Script.exec,Atom.exec,Comparison.target,ptr,rd,ports,link,Incidence.Native.values,
      Incidence.Native.aux,own,Incidence.Native.ownerWord,zero,Store.put,page]
  | some u =>
    have head := ok.lanes k _ (ok.room k i _ own)
    change s.heap.lookup (c.link k (.head u))=some _ at head
    simp [readOwner,readState,ops,Script.exec,Atom.exec,Comparison.target,ptr,rd,ports,link,Incidence.Native.values,
      Incidence.Native.aux,own,Incidence.Native.ownerWord,zero,Store.put,page,Directory.sites,head,Directory.tail]

def accept : Code := .branch (.equal 4 11) .skip (assign (.clear 11))
def agreement (k : Lane) : Code := .seq (readOwner k) accept

theorem agreement_exec {s : Mem} {c e state i} (ok : At c e s.heap state) (k : Lane) (line : Ref.line i∈c.nodes.live)
    (dest : Option ℕ) (room : Room c dest) (ptr : s.reg 10=.ptr (c.nodes.address (.line i))) (target : s.reg 11=page c dest)
    (zero : s.reg 13=.nil) :
    ∃ t,(agreement k).exec s=some t ∧ t.heap=s.heap ∧ t.reg 10=s.reg 10 ∧ t.reg 12=s.reg 12 ∧
      t.reg 13=s.reg 13 ∧ t.reg 11=page c (agree dest ((k.get state).owner i)) := by
  let old := (k.get state).owner i
  let z := readState s c k i old
  have first := owner_exec ok k line ptr zero
  by_cases eq : dest=old
  · refine ⟨z,?_,rfl,rfl,rfl,rfl,?_⟩
    · simp [agreement,Script.exec,first,accept,Comparison.target,readState,Store.put,target,eq,z,old]
    · change s.reg 11=page c (agree dest old);simpa [agree,eq] using target
  · have ne : page c old≠page c dest := fun h => eq ((page_inj (ok.room k i) room).mp h).symm
    refine ⟨z.put 11 .nil,?_,rfl,rfl,rfl,rfl,?_⟩
    · change (readOwner k).exec s >>= accept.exec = _
      rw [first]
      change accept.exec z=_
      simp [accept,z,readState,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,Store.put,target,ne]
    · change Word.nil=page c (agree dest old);simp [agree,eq,page,Incidence.Native.ownerWord]

theorem agree_room {c : Directory} {x y} (room : Room c x) : Room c (agree x y) := by
  by_cases eq : x=y
  · simpa [agree,eq] using room
  · simp [Room,agree,eq]

end DCH.IntervalTree.Registry.Native
