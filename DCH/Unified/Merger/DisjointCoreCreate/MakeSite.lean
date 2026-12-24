module
public import DCH.Unified.Merger.DisjointCoreCreate.BoundaryTree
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

open Bridge (localCall local_runs bottom prepend_heap)
open TieBookWrapper (rightRead)
open SymbolicCreate (HeapSub)
namespace Archive

def headArgs (side : Bool) : Step 35 10 := .seqList [.copy 0 3,.copy 32 1,.copy 33 2,
  .copy 34 0,.const (if side then 3 else 2) 4]

def link (side : Bool) : Routine 35 10 :=
  .seq 9 ((headArgs side).toRoutine 9) (localCall prependSite)

def makeSite (side : Bool) (l r : Kind) : Routine 35 10 := .seq 9 (build l r) (link side)

def fresh (lo hi : BoundRec) (vs : List Loc) (r : ℝ) (w : Word) (q : ℕ)
    (k : Heap) (side : Bool) : SiteData :=
  ⟨0,lo,hi,w,vs,vs.map (Payload.key r),q,k,none,side,true,false,false⟩

variable {s : Wide} {a b : EndSpec} {r : ℝ} {vs : List Loc} {f g h : Heap} {next_ : Option ℕ}

theorem link_runs (side : Bool) {lo hi : BoundRec} (vs : List Loc) (r : ℝ) (q : ℕ) (k : Heap)
    (ptr : s.reg 34 = optPtr next_) (head : SiteHead s.heap (optPtr next_))
    (l : s.reg 32 = .ptr lo.addr) (u : s.reg 33 = .ptr hi.addr) :
    ∃ t i, let z := (fresh lo hi vs r (s.reg 0) q k side).freshAt i
      (link side).Runs s t 28 (s.size+1) ∧ i ∉ s.heap ∧ t.reg 0 = .ptr i ∧
      t.heap = (updField s.heap next_ 0 (.ptr i)).insert i (siteRow z .nil (optPtr next_)) := by
  let z := fresh lo hi vs r (s.reg 0) q k side
  let y := ((((s.put 3 (s.reg 0)).put 1 (s.reg 32)).put 2 (s.reg 33)).put 0 (s.reg 34)).put
    4 (.scalar (if side then 3 else 2))
  have go : ((headArgs side).toRoutine 9).Runs s y 9 s.size := (Step.sound _ _ rfl).1
  have top : (bottom y).reg 0 = optPtr next_ := ptr
  have flags : (bottom y).reg 4 = z.flags := by
    change y.reg 4 = _;cases side <;> norm_num [y,Store.put,z,fresh,SiteData.flags]
  obtain ⟨m,i,run,fr,cur,lk,_,keep,edit⟩ := prependSite_runs (s:=bottom y) z
    (by rw [top];exact head) l u rfl flags
  obtain ⟨t,call,e,_⟩ := local_runs run
  subst m
  rw [top] at lk keep edit
  exact ⟨t,i,(Routine.seq_runs 9 go call).mono le_rfl (max_le (by omega) le_rfl),
    fr,cur,prepend_heap head lk keep edit⟩

structure Inserted (f g : Heap) (next_ : Option ℕ) (z : SiteData)
    (a b : EndSpec) (r : ℝ) : Prop where
  rows : ∃ h, Layers f h a b z.lo z.hi z.inner r z.handle z.splitterPhi z.storage ∧
    z.addr ∉ h ∧ g = (updField h next_ 0 (.ptr z.addr)).insert z.addr (siteRow z .nil (optPtr next_))
  keys : z.keys = z.inner.map (Payload.key r)
  closed : z.closed = true
  vacant : z.owner = none

theorem makeSite_runs (side : Bool) (params : Parameters s a b)
    (path : Payload.Path s.heap (s.reg 20) (s.reg 19) vs)
    (rad : s.reg 21 = .scalar r) (ord : (vs.map (Payload.key r)).Pairwise (· < ·))
    (ptr : s.reg 34 = optPtr next_) (head : SiteHead s.heap (optPtr next_)) :
    ∃ t, ∃ z : SiteData, (makeSite side a.kind b.kind).Runs s t
      ((treeRate+78)*(1+vs.length)+109) (s.size+2*vs.length+7) ∧
      t.reg 0 = .ptr z.addr ∧ z.inner = vs ∧ z.polarity = side ∧
      Inserted s.heap t.heap next_ z a b r := by
  obtain ⟨u,lo,hi,q,k,go,layer,l,h,c⟩ := build_runs params path rad ord
  have sub : HeapSub s.heap u.heap := by
    obtain ⟨_,_,part,hg,gf,_⟩ := layer.split
    rw [part.eq];exact fun _ _ e => rightRead part.sep (rightRead hg (rightRead gf e))
  have old : SiteHead u.heap (optPtr next_) := by
    generalize optPtr next_ = w at *
    cases head with
    | nil => exact .nil
    | cons lk => exact .cons (sub _ _ lk)
  obtain ⟨t,i,run,fr,cur,out⟩ := link_runs side vs r q k (c.trans ptr) old l h
  have sz := go.output_size
  exact ⟨t,(fresh lo hi vs r (u.reg 0) q k side).freshAt i,
    (Routine.seq_runs 9 go run).mono (by omega) (by omega),cur,rfl,rfl,
    ⟨u.heap,layer,fr,out⟩,rfl,rfl,rfl⟩

end Archive
end DCH.Unified.Merger.DisjointCoreCreate
