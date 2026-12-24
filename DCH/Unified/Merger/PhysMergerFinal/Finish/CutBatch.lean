module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginBasis
import Mathlib.Tactic

/-! Run the two scrub walks before the crossing pass. They preserve the
joint frame and all lane records, including cache backlinks. -/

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

def scrubBoth := Banks.join walk walk 8

def scrubWork (low_ : Choice job false) (high_ : Choice job true) :=
  7*(low_.cs.length+high_.cs.length)+3

structure Batch (low_ : Choice job false) (high_ : Choice job true) (g : Heap)
    (bg : Basis job := .original job) : Prop where
  keys : g.keys = bg.ext.keys
  changes : ∃ m, Effect bg.ext m low_.cs ∧ Effect m g high_.cs
  west : low_.Stored g
  east : high_.Stored g

variable {bg : Basis job}

theorem Batch.lane (batch : Batch low_ high_ g bg) : ∀ d, Visible job d g
  | false => batch.west.view.lane
  | true => batch.east.view.lane

theorem Batch.away (batch : Batch low_ high_ g bg)
    (lo : i ∉ low_.cs.map Cut.addr) (hi : i ∉ high_.cs.map Cut.addr) :
    g.lookup i = bg.ext.lookup i := by
  obtain ⟨_,l,r⟩ := batch.changes
  exact (r.off i hi).trans (l.off i lo)

theorem scrubBoth_runs (low_ : Choice job false) (high_ : Choice job true)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (frame : Split g job.ext k) :
    ∃ t ext, scrubBoth.Runs (Banks.store low_.fingers high_.fingers g) t
      (scrubWork low_ high_) g.keys.card ∧ Split t.heap ext k ∧ Batch low_ high_ ext := by
  have west := view_ext actual edit false
  have east := view_ext actual edit true
  have dl := west.deck
  rw [low_.pieces] at dl
  obtain ⟨t,m,first,split,lo,_⟩ := scrub (s:=⟨low_.fingers,g⟩) frame dl rfl rfl rfl
  have west' := lo.view low_.inc west west
  have east' := lo.view low_.inc west east
  have dr := east'.deck
  rw [high_.pieces] at dr
  obtain ⟨v,ext,last,done,hi,_⟩ := scrub (s:=⟨high_.fingers,t.heap⟩) split dr rfl rfl rfl
  have go := Banks.runs 8 first last
  exact ⟨_,_,go.mono (by unfold scrubWork; omega) (max_le le_rfl first.output_size),
    done,hi.keys.trans lo.keys,⟨_,lo,hi⟩,⟨hi.view high_.inc east west',hi.retain lo.clean⟩,
    ⟨hi.view high_.inc east east',hi.clean⟩⟩

namespace Choice

def idle (job : Work root I J K G u b flip p xs h f src out) (d : Bool) : Choice job d :=
  ⟨[],[],surviving job d,[],[],job.data.lane d,rfl,rfl⟩

theorem idle_fingers (a : View job d g) :
    ∃ row, g.lookup root = some row ∧
      (idle job d).fingers = ![row (cutHeadField d),.nil,.nil,.nil,row (cutHeadField d),
        .nil,.nil,.nil,.nil,.ptr root,row (cutHeadField d),.nil,.nil,.nil,.nil,.nil] := by
  obtain ⟨_,lk,eq⟩ := a.deck.head
  refine ⟨_,lk,?_⟩
  rw [eq]
  rfl

end Choice
end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
