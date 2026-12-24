module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectTree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace PacketSite

open FingerTree24Mut (Step)
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open DisjointCoreCreate.Payload (Path entry key)
open Cursor (At keys)

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap}
  {vs : List Loc} {r : ℝ} {p q w : Word}
open Splitter (Packet firstPtr values)
open FingerTree24Mut (Item)

def loadMiddle : Routine 124 10 := DisjointCoreCreate.Payload.load.bank 92

def restoreRoots : Step 124 10 := .seqList [
  .copy 37 0,.copy 38 24,.copy 39 25,.copy 40 7,.copy 41 8,.copy 42 9]

def joinMiddle : Routine 124 10 := .seq 8 loadMiddle
  (.seq 8 (restoreRoots.toRoutine 8) (fastSplitter.join.bank 92))

theorem loadMiddle_runs (path : Path s.heap (s.reg 1) (s.reg 0) vs) (rad : s.reg 2 = .scalar r) :
    ∃ t ys, loadMiddle.Runs s t (78*vs.length+5) (s.size+vs.length) ∧
      Packet s.heap ys t.heap ∧ t.reg 31 = firstPtr ys ∧
      values ys = vs.map (entry r) ∧ ys.length = vs.length ∧
      t.reg 37 = s.reg 37 ∧ t.reg 38 = s.reg 38 ∧ t.reg 39 = s.reg 39 ∧
      t.reg 40 = s.reg 40 ∧ t.reg 41 = s.reg 41 ∧ t.reg 42 = s.reg 42 := by
  obtain ⟨u,ys,go,p,hd,e,l⟩ :=
    DisjointCoreCreate.Payload.load_runs (s:=s.base (R:=32) (K:=92)) path rad
  have call := DisjointCoreCreate.Payload.load.bank_runs (s.extra (R:=32) (K:=92)) go
  rw [Store.extend_base] at call
  exact ⟨_,ys,call,p,hd,e,l,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem restore_exec (s : ArchivePath.State) :
    ∃ t, restoreRoots.exec s = some t ∧ t.heap = s.heap ∧ t.reg 31 = s.reg 31 ∧
      t.reg 0 = s.reg 37 ∧ t.reg 24 = s.reg 38 ∧ t.reg 25 = s.reg 39 ∧
      t.reg 7 = s.reg 40 ∧ t.reg 8 = s.reg 41 ∧ t.reg 9 = s.reg 42 := by
  let u := (((((s.put 0 (s.reg 37)).put 24 (s.reg 38)).put 25 (s.reg 39)).put 7
    (s.reg 40)).put 8 (s.reg 41)).put 9 (s.reg 42)
  exact ⟨u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem joinMiddle_runs {a b : Heap} {xs ys : List (ℝ × Word)} {m n : ℕ}
    (path : Path s.heap (s.reg 1) (s.reg 0) vs) (rad : s.reg 2 = .scalar r)
    (left : Rep (s.reg 37) (s.reg 38) (s.reg 39) xs m a)
    (right : Rep (s.reg 40) (s.reg 41) (s.reg 42) ys n b)
    (part : Split s.heap (a ∪ b) f) (dis : a.Disjoint b)
    (ord : ((xs ++ vs.map (entry r) ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t g p work, joinMiddle.Runs s t work (max (s.size+vs.length)
        (f.keys.card + fastSplitter.C*(1+xs.length+vs.length+ys.length))) ∧
      Split t.heap g f ∧ fastSplitter.closed (t.reg 0) _
        (CertRefine.SplitterIO.joined xs (vs.map (entry r)) ys) p g ∧
      work+p ≤ fastSplitter.openPhi xs m + fastSplitter.openPhi ys n +
        (fastSplitter.C+78)*(1+vs.length) := by
  obtain ⟨u,mid,first,pkt,hd,eq,len,x,y,z,c,d,e⟩ := loadMiddle_runs path rad
  obtain ⟨v,ev,hp,ptr,i,j,k,l,o,b'⟩ := restore_exec u
  have second : (restoreRoots.toRoutine 8).Runs u v 11 u.size := (Step.sound _ _ ev).1
  rw [part.eq] at pkt
  obtain ⟨g,p,sep,sum⟩ := Splitter.Full.peel pkt part.sep
  let w := v.base (R:=32) (K:=92)
  rw [← x,← y,← z,← i,← j,← k] at left
  rw [← c,← d,← e,← l,← o,← b'] at right
  rw [← eq] at ord
  obtain ⟨t,n',h',work,go,heap,apart,closed,paid⟩ := fastSplitter.join_runs w xs ys mid
    a b g f m n left right p (ptr.trans hd) (hp.trans sum) dis sep ord
  have call := fastSplitter.join.bank_runs (v.extra (R:=32) (K:=92)) go
  unfold w at call
  rw [Store.extend_base,len] at call
  rw [eq] at closed
  rw [len] at paid
  have limit := first.output_size
  refine ⟨_,h',n',_,(Routine.seq_runs 8 first (Routine.seq_runs 8 second call)).mono
    le_rfl (by omega),⟨heap,apart⟩,closed,?_⟩
  rw [Nat.add_mul];omega

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
