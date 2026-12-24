module
public import DCH.Unified.Merger.DisjointCoreBack.Walk
public import DCH.Unified.Merger.TaggedBridgeSearch.Resolve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreFront TaggedBridgeSearch
open MergerReplace.Search (atAddr)
namespace Hull

def Boxes (f : Heap) : Heap → List Job → Prop
  | g, [] => g = f
  | g, z::zs => (∃ r, g.lookup z.box = some r ∧ r 0 = .ptr z.l.node ∧ r 1 = .ptr z.r.node ∧
      r 6 = boxHead zs) ∧ Boxes f (g.erase z.box) zs

def Contact (x : Data) (v : Loc) := ∃ b, v ∈ x.lane b

def readBox : Micro := .seqList [.read 1 0 5,.read 1 1 6,.read 1 6 7,.free 1,.copy 7 1]
def resolve : TieBookWrapper.Code := .seq 8 (readBox.toRoutine 8)
  (.seq 8 (resolveContactRoutine 5 5) (resolveContactRoutine 6 6))

variable {s : Mem} {h f g : Heap} {x : Data} {j : Bypasses}
  {z : Job} {zs : List Job} {v : Loc}

theorem lookup (a : Tracks x j h) (p : Contact x v) (part : Split s.heap h g)
    {r : Fin 16} (cur : s.reg r = .ptr v.node) :
    ∃ t, (resolveContactRoutine r r).Runs s t 1 s.size ∧ t.heap = s.heap ∧
      t.reg r = .ptr v.addr ∧ ∀ k, k ≠ r → t.reg k = s.reg k := by
  obtain ⟨b,m⟩ := p
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have le : i < (path x b).length := by simp [path_length,nodes,hi]
  have physical : Index x b (j b) s.heap :=
    ⟨(a.lane b).toLayout,fun _ n => part.read ((a.lane b).nodeRow _ n)⟩
  have ptr : s.reg r = .ptr (addr x b i) := by simp [addr,nodes,atAddr,hi,cur]
  obtain ⟨t,go,hp,hit,keep⟩ := resolveContactRoutine_runs (locAddr:=atAddr ((x.lane b).map Loc.addr))
    physical le ptr r
  exact ⟨_,go,hp,by simpa [atAddr,hi] using hit,keep⟩

theorem releaseBox (sp : Split s.heap h g) (live : z.box ∈ g) :
    Split (s.heap.erase z.box) h (g.erase z.box) := by
  have inv : Split s.heap g h := ⟨sp.eq.trans (rows_union_comm sp.sep),rows_disjoint_comm sp.sep⟩
  have out := inv.erase live
  exact ⟨out.eq.trans (rows_union_comm out.sep),rows_disjoint_comm out.sep⟩

theorem resolve_runs (a : Tracks x j h) (left : Contact x z.l) (right : Contact x z.r)
    (part : Split s.heap h g) (tape : Boxes f g (z::zs)) (cur : s.reg 1 = .ptr z.box) :
    ∃ t, resolve.Runs s t 13 s.size ∧ Split t.heap h (g.erase z.box) ∧
      t.reg 5 = .ptr z.l.addr ∧ t.reg 6 = .ptr z.r.addr ∧ t.reg 1 = boxHead zs ∧
      t.reg 0 = s.reg 0 ∧ t.reg 2 = s.reg 2 ∧ t.reg 8 = s.reg 8 := by
  obtain ⟨r,lk,l,u,n⟩ := tape.1
  have rd : s.heap.lookup z.box = some r := by rw [part.eq];exact TieBookWrapper.rightRead part.sep lk
  let y := ((s.put 5 (.ptr z.l.node)).put 6 (.ptr z.r.node)).put 7 (boxHead zs)
  let m : Mem := ⟨(y.put 1 (boxHead zs)).reg,s.heap.erase z.box⟩
  have ev : readBox.exec s = some m := by
    simp +decide [readBox,Step.seqList,Step.exec,cur,rd,l,u,n,Finmap.mem_of_lookup_eq_some rd,
      Store.put,m,y]
  have go : (readBox.toRoutine 8).Runs s m 9 s.size := (Step.sound _ _ ev).1
  have split : Split m.heap h (g.erase z.box) := releaseBox part (Finmap.mem_of_lookup_eq_some lk)
  obtain ⟨v,one,hp,dst,keep⟩ := lookup a left split (r:=5) rfl
  have sp : Split v.heap h (g.erase z.box) := hp.symm ▸ split
  obtain ⟨t,two,eq,dest,k⟩ := lookup a right sp (r:=6) (keep 6 (by decide))
  have sz := one.output_size
  have ms := go.output_size
  refine ⟨_,(Routine.seq_runs 8 go (Routine.seq_runs 8 one two)).mono le_rfl (by omega),
    by rw [eq];exact sp,(k _ (by decide)).trans dst,dest,?_,?_,?_,?_⟩
  all_goals rw [k _ (by decide),keep _ (by decide)];rfl

end Hull

end DCH.Unified.Merger.DisjointCoreBack
