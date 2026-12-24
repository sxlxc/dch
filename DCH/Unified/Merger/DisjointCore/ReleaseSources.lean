module
public import DCH.Unified.Merger.DisjointCore.Start
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open InitLane
open TieBookWrapper (Split)
open FingerTree24Mut (Step)

namespace ReleaseSources

/-- The temporary header records the physical order of the two freshly
indexed sources, before the site and hull lists have been constructed. -/
def order : Fields 33 := .child 3 search.lift.lift (.child 1 locators
  (.child 2 search.lift.lift (.child 0 locators .empty)))

def pack : Step 35 10 := .seqList [.alloc 9,.write 9 0 17,.write 9 1 0,
  .write 9 2 18,.write 9 3 10,.copy 9 0]

def header (s : Wide) : Row := ![s.reg 17,s.reg 0,s.reg 18,s.reg 10,
  .nil,.nil,.nil,.nil,.nil,.nil]

def free : Routine 35 10 := .seq 8 (pack.toRoutine 8) (order.chain 9).code
def rate := (order.chain 9).rate+12

variable {d : Directory} {I : Inputs} {f m h : Heap} {s : Wide}

private theorem extend {a : Heap} (part : Split h a (m ∪ f)) (sep : m.Disjoint f) :
    Split h (a ∪ m) f ∧ a.Disjoint m := by
  obtain ⟨am,af⟩ := rows_disjoint_union_right.mp part.sep
  exact ⟨⟨by rw [part.eq,Finmap.union_assoc],rows_disjoint_union_left.mpr ⟨af,sep⟩⟩,am⟩

theorem ordered (l : Indexed d I false f m (s.reg 17) (s.reg 18))
    (r : Indexed d I true m s.heap (s.reg 0) (s.reg 10)) :
    ∃ a, Split s.heap a f ∧ order.owns (header s) a := by
  obtain ⟨_,_,_,z,g,_,_,_,_,_,_,p,sep,_,_,_,_,loc,tag,_⟩ := l.parts
  obtain ⟨_,_,_,y,k,_,_,_,_,_,_,q,away,_,_,_,_,other,index,_⟩ := r.parts
  obtain ⟨left,gz⟩ := extend p sep
  have yp : Split (y ∪ m) y ((g ∪ z) ∪ f) := by rw [← left.eq];exact ⟨rfl,away⟩
  obtain ⟨joint,yg⟩ := extend yp left.sep
  rw [joint.eq] at q
  obtain ⟨ready,ky⟩ := extend q joint.sep
  exact ⟨_,ready,k,_,rfl,ky,index,y,_,rfl,yg,other,g,z,rfl,gz,tag,z,∅,
    Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _),loc,rfl⟩

theorem free_runs (l : Indexed d I false f m (s.reg 17) (s.reg 18))
    (r : Indexed d I true m s.heap (s.reg 0) (s.reg 10)) :
    ∃ t, free.Runs s t (rate*(2+(s.size-f.keys.card))) (s.size+1) ∧ t.heap = f := by
  obtain ⟨a,part,children⟩ := ordered l r
  let i := s.heap.keys.sup Nat.succ
  let u : Wide := ⟨((s.put 9 (.ptr i)).put 0 (.ptr i)).reg,s.heap.insert i (header s)⟩
  have ev : pack.exec s = some u := by
    simp +decide [pack,Step.seqList,Step.exec,Store.put,i,u]
    congr 1;funext j;fin_cases j <;> rfl
  have run : (pack.toRoutine 8).Runs s u 11 (s.size+1) := (Step.sound _ _ ev).1
  obtain ⟨fr,nf⟩ := part.fresh (i:=i) (fresh_notMem_heap _)
  have now := part.insert nf (header s)
  have own : (order.chain 9).owns (u.reg 0) (a.insert i (header s)) := by
    have sep : a.Disjoint ((∅ : Heap).insert i (header s)) := by
      intro j m n
      exact fr (((Finmap.mem_insert.mp n).resolve_right Finmap.notMem_empty) ▸ m)
    have eq : a.insert i (header s) = a ∪ (∅ : Heap).insert i (header s) := by
      rw [rows_union_comm sep,← Finmap.insert_union,Finmap.empty_union]
    rw [eq]
    exact Chain.cons children Chain.nil Finmap.notMem_empty sep
  obtain ⟨t,call,out⟩ := (order.chain 9).sound u own now.eq now.sep
  refine ⟨_,(Routine.seq_runs 8 run call).mono ?_ (max_le le_rfl run.output_size),out⟩
  rw [keys_insert_card_of_notMem _ (by simpa only [Finmap.mem_keys] using fr),rate,
    Store.size,part.size,Nat.add_sub_cancel,Nat.add_mul,show 1+(a.keys.card+1) = 2+a.keys.card by omega]
  omega

end ReleaseSources


open ReleaseSources (free rate)
open TieBookWrapper (volume)

def releaseSourcesRoutine : Routine R_core 10 := free.bank spare

theorem releaseSources_runs {d I f} {s : Store R_core 10} (src : Sources d I f s) :
    ∃ t, releaseSourcesRoutine.Runs s t (rate*(2+(s.size-f.keys.card))) (s.size+1) ∧ t.heap = f := by
  obtain ⟨m,l,r⟩ := src.parts
  obtain ⟨t,go,out⟩ := ReleaseSources.free_runs (s:=wide s) l r
  have call := free.bank_runs (s.extra (R:=35) (K:=spare)) go
  have eq : (wide s).extend (s.extra (R:=35) (K:=spare)) = s := Store.extend_base s
  rw [eq] at call
  exact ⟨_,call,out⟩

theorem sources_roundtrip (d : Directory) (I : Inputs) (s : Store R_core 10) (f : Heap)
    (a b : List ℕ) (legal : I.Legal) (heap : s.heap = f) (dir : DirStored10 d f I.points)
    (left : Packet10 d f (s.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 d f (s.reg ⟨1,by have := hregs;omega⟩) I.right b) :
    ∃ t, (Routine.seq ⟨8,by have := hregs;omega⟩ buildSourcesRoutine releaseSourcesRoutine).Runs s t
      ((738+rate*28)*volume I) (f.keys.card+3*(I.left.length+I.right.length)+27) ∧ t.heap = f := by
  obtain ⟨u,one,src⟩ := buildSources_runs d I s f a b legal heap dir left right
  obtain ⟨t,two,out⟩ := releaseSources_runs src
  have sz := one.output_size
  refine ⟨_,(Routine.seq_runs _ one two).mono ?_ (by omega),out⟩
  rw [Nat.add_mul,Nat.mul_assoc]
  have le : 2+(u.size-f.keys.card) ≤ 28*volume I := by unfold volume;omega
  exact Nat.add_le_add (by unfold volume;omega) (Nat.mul_le_mul_left _ le)

end DCH.Unified.Merger.DisjointCore
