module

public import DCH.Parametric.TicketTreeFlagsIssue
import Mathlib.Tactic

/-! A lookup initializes a fresh flag once. Later changes write just the owner field. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree.Flags
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical

variable {h frame k : ArenaRows} {s t : Wide} {b : TicketBook} {d e : Directory} {p q : Point}
  {n i j : ℕ} {f : Point → Status} {r : Record}

def observe : Script 24 6 := .branch (.equal 16 23) (load 18 2 20) (assign (.clear 20))

def select : Status → Script 24 6
  | .absent => assign (.clear 20)
  | .stale => assign (.copy 18 20)
  | .revived => assign (.constant 1 20)

def commit (op : Script 24 6) : Script 24 6 := .seq op (.atom (.write 18 2 20))

def written (s : Wide) (k frame : ArenaRows) (w : Word) : Wide :=
  ⟨(s.put 20 w).reg,k ∪ frame⟩

theorem commit_exec {op : Script 24 6} {w : Word}
    (heap : s.heap=h ∪ frame) (rd : h.lookup i=some r) (ptr : s.reg 18=.ptr i)
    (go : op.exec s=some (s.put 20 w)) :
    (commit op).exec s=some (written s (patch h i r w) frame w) := by
  rw [commit,Script.exec,go,Option.bind_some]
  have live := Finmap.mem_of_lookup_eq_some rd
  simp [written,Script.exec,Atom.exec,Store.put,ptr,heap,Finmap.lookup_union_left live,rd,
    Finmap.insert_union,patch]

theorem Issued.resolve (a : Issued h s f n p i d b)
    (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame) :
    ∃t k,((Flags.commit observe).code 0).Runs s t 5 s.size ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Ready k t f n p ∧ t.reg 18=.ptr i ∧ t.reg 20=encode i (f p) := by
  obtain ⟨r,rd,word⟩ := record a.tree a.mem
  have hit : s.heap.lookup i=some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have go : observe.exec s=some (s.put 20 (encode i (f p))) := by
    rw [←a.current]
    by_cases eq : s.reg 16=s.reg 23 <;>
      simp [observe,load,assign,Script.exec,Comparison.target,eq,Atom.exec,a.ptr,hit,word,Assignment.eval]
  have run := ((Flags.commit observe).sound 0 (commit_exec heap rd a.ptr go)).1
  refine ⟨_,_,run.mono (by decide) le_rfl,rfl,?_,a.commit (t:=written s (patch h i r (encode i (f p))) frame (encode i (f p))) rd ⟨rfl,rfl,rfl⟩ a.ptr,a.ptr,rfl⟩
  intro j m
  apply dis j
  exact Finmap.mem_keys.mp (by simpa only [patch_keys rd] using Finmap.mem_keys.mpr m)

def set (z : Status) := (commit (select z)).code 0

theorem set_runs (a : Ready h s f n p) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (z : Status) :
    ∃t k,(set z).Runs s t 4 s.size ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧ k.keys=h.keys ∧
      Ready k t (Function.update f p z) n p := by
  obtain ⟨d,b,v,i,mem,key,ptr⟩ := a
  obtain ⟨r,rd,_⟩ := record v.tree mem
  have go : (select z).exec s=some (s.put 20 (encode i z)) := by
    cases z <;> simp [select,encode,assign,Script.exec,Atom.exec,Assignment.eval,ptr]
  have run := ((commit (select z)).sound 0 (commit_exec heap rd ptr go)).1
  refine ⟨_,_,run.mono (by cases z <;> decide) le_rfl,rfl,?_,patch_keys rd _,
    v.replace (t:=written s (patch h i r (encode i z)) frame (encode i z)) mem key rd ⟨rfl,rfl,rfl⟩ ptr z⟩
  intro j m
  apply dis j
  exact Finmap.mem_keys.mp (by simpa only [patch_keys rd] using Finmap.mem_keys.mpr m)

end DCH.Parametric.Outer.Catalog.TicketTree.Flags
