module
public import DCH.Unified.Merger.DisjointCoreWindow.ResumeBody
public import DCH.Unified.Merger.DisjointCoreWindow.ExtendSite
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

open SplitterFast

variable {s t : ArchivePath.State} {z : SiteData} {h f : Heap} {p q w : Word}
  {opposite : List Loc}

structure ResumeInput (s : ArchivePath.State) (z : SiteData) (h f : Heap) (w : Word)
    (opposite : List Loc) : Prop where
  split : Split s.heap z.storage (h ∪ f)
  dis : h.Disjoint f
  row : ∃ p q, At h z p q w .nil .nil .nil .nil
  unique : (keys z).Nodup
  current : s.reg 32 = .ptr z.addr
  slice : Cursor.Slice opposite (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36)

def fetchTree : Step 124 10 := .read 32 4 0

theorem ResumeInput.fetch (input : ResumeInput s z h f w opposite) :
    (fetchTree.toRoutine 8).Runs s (s.put 0 z.handle) 1 s.size := by
  obtain ⟨_,_,rd⟩ := input.row
  have ev : fetchTree.exec s = some (s.put 0 z.handle) := by
    simp [fetchTree,Step.exec,input.current,(input.split.swap input.dis).1.read rd.site]
    rfl
  exact (Step.sound _ _ ev).1

def reopenSingle (side : Bool) : Routine 124 10 :=
  .seq 8 (fetchTree.toRoutine 8) (.seq 8 resumeTree ((directFinish side).toRoutine 8))

structure Reopened (s t : ArchivePath.State) (z : SiteData) (h f : Heap) (w : Word)
    (opposite : List Loc) (side : Bool) : Prop where
  released : ∃ i, z.handle = .ptr i ∧ i ∉ t.heap ∧ t.heap.keys = s.heap.keys.erase i
  next : t.reg 4 = w
  result : ∃ root n a g l u head tail west east m,
    let y := opened z side z.inner z.keys root n a
    Rep y.handle l u y.entries n a ∧ y.splitterPhi = fastSplitter.openPhi y.entries n ∧
    Split t.heap g (a ∪ f) ∧ a.Disjoint f ∧ g.keys = h.keys ∧
    At g y l u w head tail west east ∧ Cursor.Slice opposite head tail west east ∧
    (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧ m ≤ 4*z.entries.length+4 ∧
    siteReserve y = siteReserve z + rate_sp*(K_step*m)

theorem reopenSingle_exact (input : ResumeInput s z h f w opposite)
    (wrap : Suspended z false) (side : Bool) :
    ∃ t, (reopenSingle side).Runs s t 63 s.size ∧ Reopened s t z h f w opposite side ∧
      ∃ root n a l u m,
        let y := opened z side z.inner z.keys root n a
        Rep y.handle l u y.entries n a ∧
        At t.heap y l u w (s.reg 33) (s.reg 34) (s.reg 35) (s.reg 36) ∧
        m ≤ 4*z.entries.length+4 ∧ siteReserve y = siteReserve z + rate_sp*(K_step*m) := by
  obtain ⟨p,q,rd⟩ := input.row
  obtain ⟨u,a,run,rel⟩ := resumeTree_runs (s:=s.put 0 z.handle) wrap input.split rfl
  obtain ⟨n,m,rep,bound,fee⟩ := rel.single
  have keep (i : Fin 124) (le : 32 ≤ i.val) : u.reg i = s.reg i := by
    rw [rel.keep i le];simp [Store.put,show i ≠ 0 by omega]
  obtain ⟨sp,dis⟩ := rel.split.swap input.dis
  obtain ⟨t,g,ev,part,sz,installed,away,next⟩ := directFinish_exec
    ((keep 32 (by decide)).trans input.current) sp rd input.unique side z.inner z.keys n a
  have finish : ((directFinish side).toRoutine 8).Runs u t 33 u.size := (Step.sound _ _ ev).1
  have whole := Routine.seq_runs 8 input.fetch (Routine.seq_runs 8 run finish)
  rw [keep 33 (by decide),keep 34 (by decide),keep 35 (by decide),keep 36 (by decide)] at installed
  have pay : rate_sp * fastSplitter.openPhi z.entries n + I_walk*z.inner.length =
      siteReserve z + rate_sp*(K_step*m) := by
    rw [fee,Nat.mul_add,siteReserve];omega
  refine ⟨t,whole.mono le_rfl (max_le le_rfl (max_le le_rfl run.output_size)),⟨?_,next,
    _,n,a,g,_,_,_,_,_,_,m,rep,rfl,part,dis,sz,installed,input.slice,away,bound,pay⟩,
    _,n,a,_,_,m,rep,⟨part.read installed.site,part.read installed.lo,part.read installed.hi⟩,bound,pay⟩
  · obtain ⟨i,handle,off,erased⟩ := rel.freed
    have eq : t.heap.keys = u.heap.keys := by simp only [part.eq,sp.eq,Finmap.keys_union,sz]
    refine ⟨i,handle,fun hit => off (Finmap.mem_keys.mp (eq ▸ Finmap.mem_keys.mpr hit)),?_⟩
    rw [eq,← erased,Finmap.keys_erase];rfl

theorem reopenSingle_runs (input : ResumeInput s z h f w opposite)
    (wrap : Suspended z false) (side : Bool) :
    ∃ t, (reopenSingle side).Runs s t 63 s.size ∧ Reopened s t z h f w opposite side := by
  obtain ⟨t,run,post,_⟩ := reopenSingle_exact input wrap side
  exact ⟨t,run,post⟩

end PacketSite
end DCH.Unified.Merger.DisjointCoreWindow
