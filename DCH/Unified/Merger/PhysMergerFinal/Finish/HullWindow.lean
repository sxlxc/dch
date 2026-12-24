module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenJobs
import Mathlib.Tactic

/-! Recover the saved predecessor, successor and head of the old upper hull. Padding keeps the head and both neighbors outside the deletion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

structure HullRead (job : Work root I J K G u b flip p xs h f src out) (win : Hull.Window) : Prop where
  rootAt : win.root = root
  pivot : ∃ r, h.lookup (u p) = some r ∧ r 8 = .ptr win.pre ∧ r 9 = .ptr win.post
  head : ∃ r, h.lookup root = some r ∧ r 8 = win.head
  old : ∃ l r, job.x.hull.map Loc.addr = l ++ win.pre :: (u p) :: win.post :: r
  top : win.head = front (job.x.hull.map Loc.addr)
  stop : win.head ≠ .ptr (u p)
  survives : ∀ i ∈ job.x.hull.map Loc.addr, i ≠ u p → i ∈ job.data.all.map Loc.addr
  pre : win.pre ∈ job.data.all.map Loc.addr
  post : win.post ∈ job.data.all.map Loc.addr
  start : ∃ i ∈ job.data.all.map Loc.addr, win.head = .ptr i

private theorem padded_cut (logic : Logical x I K u) (m : p ∈ I.visible) :
    ∃ (l r : List ℕ) (a c : ℕ),
      x.hull.map Loc.addr = l ++ a :: u p :: c :: r := by
  obtain ⟨a,b,c,d,e,f,_,_,eq⟩ := logic.publicOrder
  obtain ⟨l,r,shape⟩ := List.append_of_mem m
  rw [eq,shape,List.map_append,List.map_cons,←List.append_assoc,List.append_assoc _ (u p :: _),
    List.cons_append]
  generalize nl : [a.addr,b.addr,c.addr] ++ l.map u = left
  generalize nr : r.map u ++ [d.addr,e.addr,f.addr] = right
  cases left using List.reverseRecOn with
  | nil => simp at nl
  | append_singleton left a =>
    cases right with
    | nil => simp at nr
    | cons b right => exact ⟨left,right,a,b,by
        simpa using congrArg₂ (· ++ ·) nl (congrArg (List.cons (u p)) nr)⟩

private theorem unpivot (job : Work root I J K G u b flip p xs h f src out)
    (m : i ∈ job.x.all.map Loc.addr) (ne : i ≠ job.a.pivot.addr) :
    i ∈ job.data.all.map Loc.addr := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,md⟩ := Ticket.locate mv
  by_cases eq : d = b
  · subst d
    obtain ⟨l,r,old,new⟩ := job.post.model.span
    have keep : v ∈ job.data.lane b := by
      rw [old] at md
      rw [new]
      have off : v ≠ job.a.pivot := by rintro rfl;exact ne rfl
      simp only [List.mem_append,List.mem_cons,off,false_or] at md
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      tauto
    exact List.mem_map_of_mem (inAll keep)
  have e : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  subst d
  rw [←job.post.model.other] at md
  exact List.mem_map_of_mem (inAll md)

private theorem neighbors {l r : List ℕ} {a c : ℕ}
    (nd : (x.hull.map Loc.addr).Nodup)
    (shape : x.hull.map Loc.addr = l ++ a :: v.addr :: c :: r)
    {z t : Word} (ports : x.hullLinks v z t) :
    z = .ptr a ∧ t = .ptr c := by
  let ids := x.hull.map Loc.addr
  have shape' : ids = (l ++ [a]) ++ v.addr :: c :: r := by simp [shape,ids]
  have mem : v.addr ∈ ids := by simp [shape']
  rw [Data.hullLinks,ite_eq_left mem] at ports
  have hi : (l ++ [a]).length < ids.length := by simp [shape']
  have idx := nd.idxOf_getElem _ hi
  have pt : ids[(l ++ [a]).length] = v.addr := by simp [shape']
  change ids.idxOf ids[(l ++ [a]).length] = _ at idx
  rw [pt] at idx
  have prev_ : prev ids (ids.idxOf v.addr) = .ptr a := by
    rw [idx,prev,shape',List.take_left,List.getLast?_concat];rfl
  have next_ : DisjointCore.next ids (ids.idxOf v.addr) = .ptr c := by
    rw [idx,DisjointCore.next,shape',List.getElem?_append_right (by omega)]
    simp [optPtr]
  exact ⟨ports.1.trans prev_,ports.2.trans next_⟩

theorem hull_window (job : Work root I J K G u b flip p xs h f src out)
    (edit : PerturbedEdit I K b p xs J G flip) : ∃ win : Hull.Window, HullRead job win := by
  obtain ⟨_,_,before⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := before.input
  obtain ⟨l,r,a,c,shape⟩ := padded_cut before.logical edit.pivot.1
  have nd := live.graph.simple
  have distinct := nd
  rw [shape] at distinct
  obtain ⟨pre,tail,apart⟩ := List.nodup_append.mp distinct
  have ends := List.nodup_cons.mp tail
  have left : a ≠ u p := fun e => ends.1 (e.symm ▸ List.mem_cons_self)
  have right : c ≠ u p := fun e => (List.nodup_cons.mp ends.2).1 (e ▸ List.mem_cons_self)
  have keep (i) (m : i ∈ job.x.hull.map Loc.addr) (ne : i ≠ u p) :
      i ∈ job.data.all.map Loc.addr := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact unpivot job (List.mem_map_of_mem (live.graph.hull mv)) (by rw [before.pivot];exact ne)
  have start : ∃ i ∈ job.data.all.map Loc.addr, front (job.x.hull.map Loc.addr) = .ptr i ∧ i ≠ u p := by
    cases l with
    | nil => exact ⟨a,keep _ (by simp [shape]) left,by rw [shape];rfl,left⟩
    | cons j l =>
      have ne : j ≠ u p := apart _ List.mem_cons_self _ (.tail _ List.mem_cons_self)
      exact ⟨j,keep _ (by simp [shape]) ne,by rw [shape];rfl,ne⟩
  obtain ⟨i,mi,head,ne⟩ := start
  refine ⟨⟨root,a,c,front (job.x.hull.map Loc.addr)⟩,rfl,?_,⟨_,before.header,rfl⟩,⟨l,r,shape⟩,rfl,
    fun hit => ne (Word.ptr.inj (head.symm.trans hit)),keep,
    keep _ (by simp [shape]) left,keep _ (by simp [shape]) right,i,mi,head⟩
  obtain ⟨pre,post,cut⟩ := before.near.span
  have present : job.a.pivot ∈ job.x.lane b := by simp [cut]
  have mv := inAll present
  obtain ⟨i,hi,at_⟩ := List.mem_iff_getElem.mp present
  obtain ⟨_,_,_,z,t,ports,rd⟩ := (live.graph.lanes b).cells i hi
  rw [at_] at ports rd
  obtain ⟨lo,hi⟩ := neighbors nd (l:=l) (r:=r) (a:=a) (c:=c)
    (v:=job.a.pivot) (by rw [before.pivot];exact shape) ports
  rw [←before.pivot]
  exact ⟨_,Extract.view_read live ov mv (live.placed.loc _ (List.mem_toFinset.mpr mv) _ rd),lo,hi⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
