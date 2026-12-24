module
public import DCH.Unified.Merger.SpineCore.CompareInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Compare
open Physical.BridgeCode (Script ops Atom)
open Shadow
open SymbolicCreate (TaggedPointRow)

variable {s : Mem} {b : BoundRec} {w : Args} {high useExit : Bool}

theorem prepare_exec (cur : s.reg 13 = .ptr b.addr)
    (rd : Bound s.heap b) (src : Input s.heap b high useExit w) :
    ∃ t, (prepareArgs high useExit).exec s = some t ∧
      t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧ Ready t w := by
  obtain ⟨r,lk,k,v,l,a⟩ := rd
  let u := (s.put 6 (.scalar b.kind.code)).put 7 (.scalar 0)
  have pre : (prepareArgs high useExit).exec s =
      (if b.kind.code = 0 then crossing high else established useExit).exec u := by
    by_cases e : b.kind.code = 0 <;>
      simp +decide [prepareArgs,Script.exec,Comparison.target,ops,Atom.exec,cur,lk,k,Store.put,
        Assignment.eval,u,e]
  rw [pre]
  have ptr : u.reg 13 = .ptr b.addr := cur
  have hit : u.heap.lookup b.addr = some r := lk
  cases src with
  | origin kind c =>
    let t := (((u.put 4 (.ptr b.vertex.cache)).put 2 (.ptr b.vertex.cache)).put 3
      (.ptr b.vertex.cache)).put 5 .nil
    refine ⟨t,?_,rfl,rfl,has rfl c,has rfl c,has rfl c,rfl⟩
    norm_num [kind,Kind.code,established,Script.exec,ops,Atom.exec,ptr,hit,v,Store.put,t,Assignment.eval]
  | exit kind line m ray q e ca cb cq cr =>
    obtain ⟨d,row,da,db,dq,dr⟩ := ray
    have hd : u.heap.lookup line.addr = some d := row
    let t := ((((u.put 13 (.ptr line.addr)).put 2 (d 0)).put 3 (d 1)).put 4 (d 2)).put 5 (d 3)
    refine ⟨t,?_,rfl,rfl,has da ca,has db cb,has (by change d 2 = _;rw [dq,e];rfl) cq,
      holds_cache dr cr⟩
    norm_num [kind,Kind.code,established,Script.exec,ops,Atom.exec,ptr,hit,l,m,optPtr,
      Physical.BridgeCode.load,descriptor,t,Store.put,hd]
  | meet kind line m ray p q e pair ca cb cq cr =>
    obtain ⟨d,row,da,db,_⟩ := ray
    obtain ⟨⟨y,hy,ny⟩,z,hz,nz⟩ := pair
    have hd : u.heap.lookup line.addr = some d := row
    change u.heap.lookup _ = _ at hy hz
    let t := ((((u.put 12 (.ptr line.addr)).put 4 (d 0)).put 5 (d 1)).put 6
      (.ptr b.vertex.addr)).put 6 (.ptr (if high then q else p).addr)
    rw [e] at v a
    cases high <;> simp only [Bool.false_eq_true,↓reduceIte] at hy hz ny nz a v e
    · change u.heap.lookup q.addr = some y at hy
      change u.heap.lookup p.addr = some z at hz
      refine ⟨(t.put 3 (.ptr q.cache)).put 2 (.ptr p.cache),?_,rfl,rfl,
        has rfl ca,has rfl cb,has da cq,has db cr⟩
      simp +decide [kind,Kind.code,crossing,Script.exec,ops,Atom.exec,ptr,hit,l,m,optPtr,
        Store.put,hd,t,a,v,e,hy,ny,hz,nz]
    change u.heap.lookup p.addr = some y at hy
    change u.heap.lookup q.addr = some z at hz
    refine ⟨(t.put 2 (.ptr p.cache)).put 3 (.ptr q.cache),?_,rfl,rfl,
      has rfl ca,has rfl cb,has da cq,has db cr⟩
    simp +decide [kind,Kind.code,crossing,Script.exec,ops,Atom.exec,ptr,hit,l,m,optPtr,
      Store.put,hd,t,a,v,e,hy,ny,hz,nz]

end Compare

end DCH.Unified.Merger.SpineCore.Init
