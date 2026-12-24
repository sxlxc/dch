module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueResult
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open ArchivePath WindowQueue

def queueHeadersRoutine : Routine R_win 10 := ((build sitePorts).toRoutine 0).bank spare

def queuedSpliceRoutine (flip : Bool) : Routine R_win 10 :=
  .seq (win 8) (cleanSpliceRoutine flip) queueHeadersRoutine

structure Queued (x : Data) (r : ℕ) (b flip : Bool) (a : Anchors) (lo hi : Loc)
    (v t : Store R_win 10) (f : Heap) (zs : List SiteData) : Prop where
  order : zs.Perm (queueSites x v)
  small : zs.length ≤ 32
  head : t.reg (win 1) = front (zs.map SiteData.addr)
  keep : ArchivePath.keep (windowBank v) (windowBank t)
  reserve : archiveReserve (exterior v (x.archive false)) +
    archiveReserve (exterior v (x.archive true)) + archiveReserve zs = x.reserve
  frame : ∃ before core saved, Split v.heap before (saved ∪ f) ∧
    Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧ Linked before core (zs.map SiteData.addr) ∧
    Rows core zs ∧ Chains core (exteriorIds v x) ∧ QueueFrame x r b flip a lo hi v before saved

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem queueHeadersRoutine_runs
    (out : IndexedSpliceOutput D r I K u u' cost b p xs J G flip pkt h f x a lo hi v) :
    ∃ t zs, queueHeadersRoutine.Runs v t 1250 v.size ∧ Queued x r b flip a lo hi v t f zs := by
  obtain ⟨before,saved,part,dis,input,paths,frame⟩ := out.splice.queue_ready out.chords
  obtain ⟨y,g,zs,run,sp,log,perm,rows,head,keep⟩ := build_runs input part
  let ext := v.extra (R:=124) (K:=spare)
  let t : Store R_win 10 := y.extend ext
  have call := ((build sitePorts).toRoutine 0).bank_runs ext run
  rw [show (windowBank v).extend ext = v from Store.extend_base _] at call
  have eq : windowBank t = y := Store.base_extend ..
  refine ⟨t,zs,call,perm,?_,?_,by rw [eq];exact keep,?_,
    before,g,saved,part,sp,dis,log,rows,log.exterior paths,frame⟩
  · rw [perm.length_eq,queueSites,List.length_map];exact out.small
  · change (windowBank t).reg 1 = _
    rw [eq];exact head
  have reserve : archiveReserve zs = archiveReserve (queueSites x v) := (perm.map siteReserve).sum_eq
  rw [reserve];exact out.reserve

def C_queue : ℕ := 58238
def C_queue_space : ℕ := 12

theorem queuedSplice_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t v u' x a lo hi zs, (queuedSpliceRoutine flip).Runs s t
      (C_queue * (1 + xs.length)) (C_core * volume I + C_queue_space * (1 + xs.length) + f.keys.card) ∧
      TaggedLanes v.heap J G ∧
      IndexedSpliceOutput D r I K u u' cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi v ∧
      Queued x r b flip a lo hi v t f zs := by
  obtain ⟨v,u',x,a,lo,hi,first,lanes,out⟩ := taggedSplice_runs rep fixed edit part cur root input
  obtain ⟨t,zs,second,q⟩ := queueHeadersRoutine_runs out
  have height := first.output_size
  refine ⟨t,v,u',x,a,lo,hi,zs,(Routine.seq_runs (win 8) first second).mono ?_ ?_,lanes,out,q⟩
  · unfold C_queue;omega
  unfold C_queue_space;omega

end DCH.Unified.Merger.DisjointCoreWindow
