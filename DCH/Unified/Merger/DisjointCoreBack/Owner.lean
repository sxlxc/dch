module
public import DCH.Unified.Merger.DisjointCoreBack.Jump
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

open DisjointCoreFront

structure Job where
  box : ℕ
  site : SiteData
  before : Word
  after_ : Word
  l : Loc
  r : Loc
  a : Loc
  b : Loc
  west : Arc
  east : Arc

def Job.owner (z : Job) (i : ℕ) : OwnerRec := ⟨i,z.l,z.r,z.a,z.b⟩
def Job.update (z : Job) (j : Bypasses) := z.east.set true (z.west.set false j)
def Job.Ports (z : Job) (x : Data) :=
  z.west.Valid x false ∧ z.east.Valid x true ∧
  z.a.node = addr x z.west.lane z.west.src ∧ z.l.node = addr x z.west.lane z.west.dst ∧
  z.b.node = addr x z.east.lane z.east.src ∧ z.r.node = addr x z.east.lane z.east.dst

structure Job.Ready (z : Job) (x : Data) (h : Heap) (tail : Word) : Prop where
  inbox : ∃ r, h.lookup z.box = some r ∧ r 0 = .ptr z.l.node ∧ r 1 = .ptr z.r.node ∧
    r 2 = .ptr z.a.node ∧ r 3 = .ptr z.b.node ∧ r 5 = .ptr z.site.addr ∧ r 6 = tail
  header : h.lookup z.site.addr = some (siteRow z.site z.before z.after_)
  vacant : z.site.owner = none
  apart : Away x z.site.addr
  external : Away x z.box
  ports : z.Ports x

def Job.Written (z : Job) (h : Heap) (i : ℕ) :=
  h.lookup i = some (ownerRow (z.owner i) z.site.addr) ∧
  h.lookup z.site.addr = some (siteRow (z.site.assign (z.owner i)) z.before z.after_)

abbrev OwnerStore := Store 18 10
def unpackBox : Step 18 10 := .seqList [.read 16 0 1,.read 16 1 2,.read 16 2 3,
  .read 16 3 4,.read 16 5 0,.read 16 6 16]
def attach := (addOwner.toRoutine 9).bank 2
def installOne : Routine 18 10 := .seq 8 (unpackBox.toRoutine 8)
  (.seq 8 (jump false 3 1) (.seq 8 (jump true 4 2) attach))

variable {s : OwnerStore} {x : Data} {j : Bypasses} {z : Job} {w : Word}

theorem installOne_runs (a : z.Ready x s.heap w) (t : Tracks x j s.heap)
    (cur : s.reg 16 = .ptr z.box) :
    ∃ u i, installOne.Runs s u 35 (s.size+1) ∧ u.reg 16 = w ∧ u.reg 17 = s.reg 17 ∧
      i ∉ s.heap ∧ u.heap.keys = insert i s.heap.keys ∧ z.Written u.heap i ∧
      Tracks x (z.update j) u.heap ∧
      ∀ k, Away x k → k ∈ s.heap → k ≠ z.site.addr → u.heap.lookup k = s.heap.lookup k := by
  obtain ⟨r,rd,l,q,b,c,h,n⟩ := a.inbox
  let v := ((s.put 1 (.ptr z.l.node)).put 2 (.ptr z.r.node)).put 3 (.ptr z.a.node)
  let y := ((v.put 4 (.ptr z.b.node)).put 0 (.ptr z.site.addr)).put 16 w
  have ev : unpackBox.exec s = some y := by
    simp +decide [unpackBox,Step.seqList,Step.exec,Store.put,cur,rd,l,q,b,c,h,n,y,v]
  have go : (unpackBox.toRoutine 8).Runs s y 11 s.size := (Step.sound _ _ ev).1
  obtain ⟨west,east,A,L,B,R⟩ := a.ports
  obtain ⟨m,one,p,k,tm,f⟩ := jump_runs (s:=y) (src:=3) (dst:=1) t west
    (by rw [← A];rfl) (by rw [← L];rfl)
  obtain ⟨g,two,o,e,tg,d⟩ := jump_runs (s:=m) (src:=4) (dst:=2) tm east
    (by rw [p,← B];rfl) (by rw [p,← R];rfl)
  have regs : g.reg = y.reg := o.trans p
  have keys : g.heap.keys = s.heap.keys := e.trans k
  have frame (i) (off : Away x i) : g.heap.lookup i = s.heap.lookup i := (d i off).trans (f i off)
  have get (i : Fin 16) : (g.base (K:=2)).reg i = y.reg (Fin.castAdd 2 i) := congrFun regs _
  obtain ⟨u,i,run,fr,_,_,part,_,site,_⟩ := addOwner_runs (s:=g.base (K:=2))
    ((get 0).trans (show y.reg 0 = .ptr z.site.addr from rfl))
    ((frame _ a.apart).trans a.header) a.vacant z.l z.r z.a z.b (get 1) (get 2) (get 3) (get 4)
  have call := (addOwner.toRoutine 9).bank_runs (g.extra (K:=2)) run
  rw [Store.extend_base] at call
  have heap : u.heap = (g.heap.insert z.site.addr
      (siteRow (z.site.assign (z.owner i)) z.before z.after_)).insert i
      (ownerRow (z.owner i) z.site.addr) := by
    rw [part.eq,single,← Finmap.insert_union,Finmap.empty_union];rfl
  have fresh : i ∉ s.heap := by rw [← Finmap.mem_keys,← keys,Finmap.mem_keys];exact fr
  have move (k) (mem : k ∈ s.heap) (ne : k ≠ z.site.addr) : u.heap.lookup k = g.heap.lookup k := by
    rw [heap,Finmap.lookup_insert_of_ne _ (show k ≠ i from fun eq => fresh (eq ▸ mem)),
      Finmap.lookup_insert_of_ne _ ne]
  have save (k : Fin 2) :
      (u.extend (g.extra (K:=2))).reg (Fin.natAdd 16 k) = y.reg (Fin.natAdd 16 k) := by
    simp [Store.extend,Store.extra,regs]
  have msz := one.output_size
  have gsz := two.output_size
  change m.size ≤ s.size at msz
  refine ⟨_,i,(Routine.seq_runs 8 go (Routine.seq_runs 8 one (Routine.seq_runs 8 two call))).mono
    le_rfl ?_,save 0,save 1,fresh,?_,⟨?_,site⟩,tg.move ?_,fun k off mem ne =>
      (move _ mem ne).trans (frame _ off)⟩
  · change max s.size (max s.size (max m.size (g.size+1))) ≤ _
    omega
  · change u.heap.keys = _
    rw [heap,keys_insert_eq,keys_insert_eq,keys,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some a.header))]
  · change u.heap.lookup i = _
    rw [heap,Finmap.lookup_insert]
  intro side k mem
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp mem
  have eq : addr x side l = (nodes x side)[l] := by simp [addr,MergerReplace.Search.atAddr,hl]
  apply move _ _ (fun e => a.apart _ (e ▸ mem))
  rw [← eq,← Finmap.mem_keys,← keys,Finmap.mem_keys]
  exact Finmap.mem_of_lookup_eq_some ((tg.lane _).nodeRow _ (by change l < (path x side).length; rwa [path_length]))

end DCH.Unified.Merger.DisjointCoreBack
