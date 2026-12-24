module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutBatch
import Mathlib.Tactic

/-! Assemble the two dependent preparations from the stored intervals.
The right interval is valid on the actual output heap of the left. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

namespace Choice

variable {z : Choice job d} {m : Mem}

def Input.work (a : z.Input) (g : Heap) := a.feed.work z.entry z.cs z.vs g

structure Fits (a : z.Input) (l : Preparation (cutHeadField d) d m) : Prop where
  bank : l.work = a.work m.heap
  retired : l.cs = z.cs
  kept : l.kept = a.kept
  vertices : l.vs = z.vs
  fences : l.hook = z.entry
  window : l.w = a.window
  persistent : l.base = retained m.heap z.cs
  successor : l.after_ = Retiring.successor z.vs z.tail

theorem Fits.plan {a : z.Input} {l : Preparation (cutHeadField d) d m} (ok : Fits a l) :
    l.plan.vs = z.vs ∧ l.plan.w = a.window ∧ l.plan.old = z.cs.map Cut.addr ∧
    l.plan.hook = z.entry ∧ l.plan.after_ = Retiring.successor z.vs z.tail := by
  obtain ⟨_,v,w,old,e,next_,_⟩ := l.spec
  exact ⟨v.trans ok.vertices,w.trans ok.window,old.trans (congrArg (List.map Cut.addr) ok.retired),
    e.trans ok.fences,next_.trans ok.successor⟩

theorem Stored.load (a : z.Input) (original : View job d job.ext) (legal : J.Legal)
    (stored : z.Stored m.heap) (clear : Exposed job d z.vs) (read : a.read m.heap) :
    ∃ l : Preparation (cutHeadField d) d m, Fits a l := by
  have deck := stored.view.deck
  rw [z.pieces] at deck
  obtain ⟨g,part,inv,slice,defs,fence⟩ := deck.cutout (fun c mc => stored.view.defs c (z.inc mc))
  have data := lane a original stored.view legal clear
  have clean : Clean g z.cs := by
    intro i mi
    obtain ⟨r,lk,eq⟩ := stored.clean i mi
    have hit : i ∈ g := by
      rw [←Finmap.mem_keys,inv.keys]
      exact List.mem_toFinset.mpr ((Cut.addr_sub _).subset mi)
    rw [part.eq,Finmap.lookup_union_left hit] at lk
    exact ⟨_,lk,eq⟩
  let l : Preparation (cutHeadField d) d m :=
    ⟨⟨z.fingers,m.heap⟩,⟨trimReg z.vs,m.heap⟩,⟨endReg (head z.vs .nil) .nil,m.heap⟩,
     ⟨endReg a.feed.markers a.feed.endMarkers,m.heap⟩,
     ⟨endReg a.feed.guards a.feed.endGuards,m.heap⟩,⟨endReg a.feed.gaps .nil,m.heap⟩,
     g,retained m.heap z.cs,z.vs,a.window,z.cs,a.kept,z.entry,Retiring.successor z.vs z.tail,
     ⟨part,inv,(Cut.addr_sub _).nodup inv.simple,clean_slice slice clean,defs,fence.entry,rfl,
      ⟨rfl,fence.back,fun _ _ => rfl⟩,rfl,rfl,rfl,rfl,rfl,data.next,
      ⟨data.lane,rfl,data.points,read.markers,read.guards,read.gaps⟩,rfl,data.simple,
      data.caches,data.fresh,fence.root,fence.live_pre,fence.post,data.last,data.pool,data.marks⟩⟩
  exact ⟨l,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Stored.after_left (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    {l : Preparation 6 false m} {a : low_.Input}
    (stored : high_.Stored m.heap) (ok : Fits a l) : high_.Stored l.output.heap := by
  have origL := view_ext actual edit false
  have origR := view_ext actual edit true
  apply stored.move
  apply l.agrees stored.view.live
  apply Finset.disjoint_left.mpr
  intro i mem hit
  have cut (m : i ∈ low_.cs.map Cut.addr) : False := by
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    exact off_true_cut (low_.inc mc) List.mem_cons_self origL mem
  simp only [Preparation.writeRows,ok.retired,ok.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  rcases hit with (e|e)|e
  · exact cut (List.mem_of_head? e)
  · exact cut (List.mem_of_getLast? e)
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact off_true_lane ((sub_lane low_.span).subset mv) origR mem

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
