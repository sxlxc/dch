module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Input
public import DCH.Unified.Merger.SpineFront.FrontRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

open Fusion

/-- Use the saved phase bank and the head in the front's main bank. -/
def frontState (t : SpineFront.FrontMem) : State :=
  ((SpineFront.phase t).put (slot (arg 9)) .nil).put (port 1) (t.reg (SpineFront.arg 1))

theorem frontState_emit (t : SpineFront.FrontMem) (i : Fin 10) :
    saved (frontState t) (Emit.source i) = saved (SpineFront.phase t) (Emit.source i) := by
  have ne : slot (Emit.source i) ≠ slot (arg 9) :=
    slots_ne (by change 10+i.val ≠ 9; omega)
  simp [reg_saved,frontState,Store.put,apart,ne]

include post
def frontSource : StageSource r I J K G b flip p xs f :=
  ⟨x,data,a,lo,hi,post.patch.some,x.archive b,by
    obtain ⟨_,_,sl⟩ := post.slab
    obtain ⟨_,_,_,live,_⟩ := sl.input
    exact ⟨_,live.graph⟩⟩

/-- The physical source, queue, caller and both live lanes are fixed
before taking the eventual geometric witnesses. -/
theorem Stage2Input.ofPostFront (legal : J.Legal) :
    ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
      e.state = frontState t ∧ e.rows = rows ∧ e.owned = owned ∧
      e.ext = ext ∧ e.frame = ext ∪ f := by
  obtain ⟨_,_,sl⟩ := post.slab
  have caller : Split (ext ∪ f) ext f := ⟨rfl,post.disjoint⟩
  filter_upwards [sl.witness,sl.logical.cert,post.model.exact,TieBookWrapper.padded legal G]
    with τ wit cert now pad
  obtain ⟨v,old,fresh,w,_,_,⟨fr⟩,al⟩ := wit
  have paths (d) : ChainAt (data.lane d) τ ((painted τ J G).side d).toFinset := by
    have eq := (now d).2.1
    exact ⟨eq.trans (pad.legal.side_canonical d),congrArg List.toFinset eq⟩
  have rev : ∀ z ∈ stream true rows, z ∈ x.archive b := by
    obtain ⟨pre,tail,eq⟩ := al.backward
    intro z m
    exact Data.mem_serial.mp (List.mem_filter.mp (show z ∈ History.plain x b by rw [eq];simp [m])).1
  let slab : Slab τ (frontSource post) :=
    ⟨v,old,fresh,post.patch.some.eval w.facts.west w.facts.east fresh,w,fr,rows,al.aligned,
      al.size.1,al.size.2,by intro d;cases d;exact al.forward;exact al.backward,
      al.count,rev,paths,cert⟩
  have ptr : (low (frontState t)).reg 1 = front (slab.sites.map SiteData.addr) := by
    simp only [reg_low,frontState,Store.put,Function.update_self]
    exact post.head
  have zero : saved (frontState t) (arg 9) = .nil := by
    simp [reg_saved,frontState,Store.put,apart]
  let input : EngineInput τ (frontSource post) :=
    ⟨slab,frontState t,ptr,post.queue,fun z m => ⟨(sl.plain _ m).2,post.closed z m⟩,
      zero,owned,ext ∪ f,post.split,post.keys⟩
  refine ⟨⟨input,ext,caller,post.pins,?_,?_,post.contiguous⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro d
    refine ⟨post.model.src d,⟨_,TaggedLane.Tagged.embed caller (post.tagged d)⟩,?_⟩
    intro v m
    have side : v.side = d := by
      obtain ⟨_,hi,rfl⟩ := List.mem_iff_getElem.mp m
      exact ((post.lanes d).cells _ hi).1
    obtain ⟨⟨_,lk,back⟩,u,⟨_,rd,ptr,mark⟩,rec_⟩ :=
      (post.live d v m).imp (sl.sheltered post.model side)
    exact ⟨⟨_,caller.read lk,back⟩,u,⟨_,caller.read rd,ptr,mark⟩,caller.read rec_⟩
  exact fun i hi => (frontState_emit t i).trans (post.blank i (by omega))

end DCH.Unified.Merger.TwoPhaseEngine
