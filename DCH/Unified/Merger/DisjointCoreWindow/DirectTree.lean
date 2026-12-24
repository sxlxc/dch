module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectInstall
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

theorem tree124 (path : Path s.heap (s.reg 1) (s.reg 0) vs) (radius : s.reg 2 = .scalar r)
    (ord : (vs.map (key r)).Pairwise (· < ·)) :
    ∃ t n g w, (treeBuild.bank 92).Runs s t w (s.size+2*vs.length+1) ∧ Split t.heap g s.heap ∧
      Rep (t.reg 0) (t.reg 24) (t.reg 25) (vs.map (entry r)) n g ∧
      w + (rate_sp*fastSplitter.openPhi (vs.map (entry r)) n + I_walk*vs.length) ≤
        (treeRate+78)*(1+vs.length) ∧
      t.reg 32 = s.reg 32 ∧ t.reg 33 = s.reg 33 ∧ t.reg 34 = s.reg 34 ∧
      t.reg 35 = s.reg 35 ∧ t.reg 36 = s.reg 36 := by
  obtain ⟨t,n,g,w,run,part,rep,fee⟩ := treeBuild_runs (s:=s.base (R:=32) (K:=92)) path radius ord
  have call := treeBuild.bank_runs (s.extra (R:=32) (K:=92)) run
  rw [Store.extend_base] at call
  exact ⟨_,n,g,w,call,part,rep,fee,rfl,rfl,rfl,rfl,rfl⟩

def directTree (side : Bool) : Routine 124 10 :=
  .seq 8 (treeBuild.bank 92) ((directFinish side).toRoutine 8)

structure BuildInput (s : ArchivePath.State) (z : SiteData) (h f : Heap) (w : Word)
    (vs opposite : List Loc) (r : ℝ) : Prop where
  empty : z.storage = ∅ ∧ z.handle = .nil ∧ z.inner = []
  split : Split s.heap h (z.storage ∪ f)
  row : ∃ p q, At h z p q w .nil .nil .nil .nil
  unique : (keys z).Nodup
  current : s.reg 32 = .ptr z.addr
  path : Path s.heap (s.reg 1) (s.reg 0) vs
  radius : s.reg 2 = .scalar r
  order : (vs.map (key r)).Pairwise (· < ·)
  slice : Cursor.Slice opposite (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36)

structure Built (heap : Heap) (z : SiteData) (h f : Heap) (w : Word)
    (vs opposite : List Loc) (r : ℝ) (side : Bool) (work : ℕ) : Prop where
  result : ∃ root n a g l u head tail west east,
    let y := opened z side vs (vs.map (key r)) root n a
    Rep y.handle l u y.entries n a ∧ y.splitterPhi = fastSplitter.openPhi y.entries n ∧
    Split heap g (a ∪ f) ∧ a.Disjoint f ∧ g.keys = h.keys ∧
    At g y l u w head tail west east ∧ Cursor.Slice opposite head tail west east ∧
    (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧
    work + siteReserve y ≤ (treeRate+78)*(1+vs.length) + 34

theorem directTree_runs {opposite : List Loc}
    (input : BuildInput s z h f w vs opposite r) (side : Bool) :
    ∃ t work, (directTree side).Runs s t work (s.size+2*vs.length+1) ∧
      t.reg 4 = w ∧ Built t.heap z h f w vs opposite r side work := by
  obtain ⟨p,q,rd⟩ := input.row
  obtain ⟨u,n,a,work,run,part,rep,fee,cur,l,b,west,east⟩ :=
    tree124 input.path input.radius input.order
  have sp := input.split
  rw [input.empty.1,Finmap.empty_union] at sp
  rw [sp.eq] at part
  obtain ⟨site,dis⟩ := part.swap sp.sep
  obtain ⟨t,g,ev,split,sz,installed,away,next⟩ := directFinish_exec
    (cur.trans input.current) site rd input.unique side vs (vs.map (key r)) n a
  have finish : ((directFinish side).toRoutine 8).Runs u t 33 u.size := (Step.sound _ _ ev).1
  rw [l,b,west,east] at installed
  refine ⟨t,_,(Routine.seq_runs 8 run finish).mono le_rfl (max_le le_rfl run.output_size),
    next,⟨u.reg 0,n,a,g,u.reg 24,u.reg 25,_,_,_,_,?_,rfl,split,dis,sz,installed,
      input.slice,away,?_⟩⟩
  · change Rep _ _ _ ((vs.map (key r)).zip (vs.map fun v => Word.ptr v.cache)) _ _
    rw [entries];exact rep
  simp only [siteReserve,opened,entries]
  omega

end PacketSite

end DCH.Unified.Merger.DisjointCoreWindow
