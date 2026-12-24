module
public import DCH.Unified.Merger.DisjointCoreCreate.ExitBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split rightRead)
open SymbolicCreate (HeapSub)
open Bridge (localCall bottom local_runs)
namespace Archive

structure EndSpec where
  kind : Kind
  vertex : Loc
  a : Loc
  b : Loc
  hitA : Option Loc
  hitB : Option Loc

def EndSpec.data (s : EndSpec) (i j : ℕ) : BoundRec :=
  ⟨j,s.kind,s.vertex,some ⟨i,s.a,s.b,s.hitA,s.hitB,none⟩⟩

def EndSpec.ready (s : EndSpec) (h : Heap) :=
  cacheLink h s.vertex ∧ cacheLink h s.a ∧ cacheLink h s.b

def EndSpec.on (s : EndSpec) (x : Data) :=
  s.vertex ∈ x.all ∧ s.a ∈ x.all ∧ s.b ∈ x.all ∧
    (∀ v ∈ s.hitA, v ∈ x.all) ∧ (∀ v ∈ s.hitB, v ∈ x.all)

structure Bound (s : EndSpec) (d : BoundRec) (h : Heap) : Prop where
  rows : ∃ i j, d = s.data i j ∧ h.keys = {i,j} ∧ i ≠ j ∧
    h.lookup i = some (lineRow ⟨i,s.a,s.b,s.hitA,s.hitB,none⟩) ∧ h.lookup j = some (boundRow d)
  own : bounds.owns (.ptr d.addr) h

variable {s : Wide} {a b : EndSpec} {f g h : Heap}

theorem EndSpec.extend (rd : a.ready f) (sub : HeapSub f g) : a.ready g := by
  have carry {v} (q : cacheLink f v) : cacheLink g v := by
    obtain ⟨r,l,e⟩ := q
    exact ⟨_,sub _ _ l,e⟩
  exact ⟨carry rd.1,carry rd.2.1,carry rd.2.2⟩

theorem bound_runs (ready : a.ready s.heap)
    (hx : s.reg 10 = optPtr (a.hitA.map Loc.cache)) (hy : s.reg 11 = optPtr (a.hitB.map Loc.cache))
    (v : s.reg 0 = .ptr a.vertex.addr) (l : s.reg 1 = .ptr a.a.addr) (r : s.reg 2 = .ptr a.b.addr) :
    ∃ t d g, (localCall (makeExitBound a.kind)).Runs s t 29 (s.size+2) ∧
      Split t.heap g s.heap ∧ Bound a d g ∧ t.reg 0 = .ptr d.addr ∧
      ∀ i : Fin 19, t.reg (Fin.natAdd 16 i) = s.reg (Fin.natAdd 16 i) := by
  obtain ⟨m,i,j,g,run,sp,k,n,lk,rd,top,own,_⟩ :=
    makeExitBound_runs a.kind (s:=bottom s) hx hy v l r ready.1 ready.2.1 ready.2.2
  obtain ⟨t,go,eq,save⟩ := local_runs run
  subst m
  rw [top] at own
  exact ⟨_,a.data i j,_,go,sp,⟨⟨_,_,rfl,k,n,lk,rd⟩,own⟩,top,save⟩

def nextArgs : Step 35 10 := .seqList [.copy 0 32,.copy 16 0,.copy 17 1,.copy 18 2,
  .copy 25 10,.copy 26 11]

def boundsCode (l r : Kind) : Routine 35 10 := .seq 9 (localCall (makeExitBound l))
  (.seq 9 (nextArgs.toRoutine 9) (localCall (makeExitBound r)))

def Parameters (s : Wide) (a b : EndSpec) :=
  a.ready s.heap ∧ b.ready s.heap ∧ s.reg 0 = .ptr a.vertex.addr ∧
  s.reg 1 = .ptr a.a.addr ∧ s.reg 2 = .ptr a.b.addr ∧ s.reg 16 = .ptr b.vertex.addr ∧
  s.reg 17 = .ptr b.a.addr ∧ s.reg 18 = .ptr b.b.addr ∧
  s.reg 10 = optPtr (a.hitA.map Loc.cache) ∧ s.reg 11 = optPtr (a.hitB.map Loc.cache) ∧
  s.reg 25 = optPtr (b.hitA.map Loc.cache) ∧ s.reg 26 = optPtr (b.hitB.map Loc.cache)

theorem pair_runs (input : Parameters s a b) :
    ∃ t lo hi g h, (boundsCode a.kind b.kind).Runs s t 71 (s.size+4) ∧
      Split t.heap h (g ∪ s.heap) ∧ g.Disjoint s.heap ∧ Bound a lo g ∧ Bound b hi h ∧
      t.reg 32 = .ptr lo.addr ∧ t.reg 0 = .ptr hi.addr ∧
      t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧ t.reg 21 = s.reg 21 ∧ t.reg 34 = s.reg 34 := by
  obtain ⟨l,r,x,y,z,i,j,k,ax,ay,bx,bY⟩ := input
  obtain ⟨u,lo,g,go,hp,d,ptr,keep⟩ := bound_runs l ax ay x y z
  let v := (((((u.put 32 (u.reg 0)).put 0 (u.reg 16)).put 1 (u.reg 17)).put 2 (u.reg 18)).put
    10 (u.reg 25)).put 11 (u.reg 26)
  have step : (nextArgs.toRoutine 9).Runs u v 11 u.size := (Step.sound _ _ rfl).1
  have rd : b.ready v.heap := EndSpec.extend (a:=b) r (show HeapSub s.heap u.heap by
    rw [hp.eq];exact fun _ _ => rightRead hp.sep)
  obtain ⟨t,hi,h,run,sp,e,cur,save⟩ := bound_runs (s:=v) rd
    ((keep 9).trans bx) ((keep 10).trans bY) ((keep 0).trans i) ((keep 1).trans j) ((keep 2).trans k)
  change Split t.heap h u.heap at sp
  rw [hp.eq] at sp
  have sz := go.output_size
  have eq : v.size = u.size := rfl
  exact ⟨_,_,_,_,_,(Routine.seq_runs 9 go (Routine.seq_runs 9 step run)).mono le_rfl
    (by omega),sp,hp.sep,d,e,(save 16).trans ptr,cur,(save 3).trans (keep 3),
    (save 4).trans (keep 4),(save 5).trans (keep 5),(save 18).trans (keep 18)⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
