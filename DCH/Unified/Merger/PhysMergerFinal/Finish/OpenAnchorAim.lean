module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorPaths
import Mathlib.Tactic

/-! Recover the neighboring locator that supplies the revised supporting line. -/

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

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


namespace SweepEdges
open ColumnRay Fusion SymbolicApply
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

open Block
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {es : List Event} {ms : List (Ticket.Mark job τ)} {is : List ℕ}
local notation "emarks" => Ticket.Mark job τ


open ArchivePath (laneIds)
open Retiring (surviving)
open CrossingWire (restrictRows restrictRows_lookup)
open Indexing (retainedIds retained_simple ext_members)

variable {g' base : Heap} {x w : SiteData} {is₀ : List ℕ}
open Arc (dummy)


variable {bound : BoundRec} {l₀' r₀' : BoundRec} {middle : Heap}
  {gs : Heap} {east : Bool}

open ArchiveWindow Second CutList
open DisjointCoreBack DCH.Merger.Physical BridgeCode
open Start.Decode Refine
variable {u₁ u₂ : Loc} {v₀ : DisjointCoreTwoPhase.State}
  {k limit : ℕ}
local notation "newJob" => Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newData" => ScanData job.data b τ (floorHeap job) (edited job τ)
   (oldInner job τ) (job.x.family τ (!b))
local notation "static" => job.data.lane (!b)

open OracleArray
open SplitterFast (fastSplitter)

open CertRefine
variable {u₃ u₄ : Loc} {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {vs₀ : List Loc} {handle : Word} {phi : ℕ}

variable {ln rn : Line} {test : Exact.Query} {addr : Word}
  {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {c d' : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

open TieBookWrapper (Row)
variable {metal : TieBookWrapper.Row} {start finish : Word}
  {legalLeft legalRight : Bool}

namespace Anchor

open TwoPhaseEngine
variable {anchor : SiteData} {v next : Loc} {line : Line}

def rayLine (back : Bool) (line : Line) (v next : Loc) : Line :=
  {line with a := if back then v else next, b := if back then next else v}

def shot (sd back : Bool) (z : SiteData) (l : Line) (w : Loc) : ColumnRay.Shot :=
  let d := boundary z back
  let ray := rayLine back l d.vertex w
  let change := {d with kind := .awaiting, line := some ray}
  ⟨{z with polarity := sd, addr := (boundary z (!back)).addr, lo := change, hi := change},
    ray,.nil,.nil,.nil,.nil,.nil,.nil⟩

structure Aim (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (east : Bool) (z : SiteData) (line : Line) (w : Loc)
    (c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))) : Prop where
  source : (boundary z (!east)).vertex ∈ job.data.lane b
  approach : Access.Facing (floorHeap job) east (boundary z (!east)).vertex (some w)
  link : (boundary z (!east)).line = some line
  kind : (boundary z (!east)).kind = .established
  probe : Ribbon.Probe job.data (!b) (floorHeap job) τ c (shot b (!east) z line w) (!east)
  neighbor : w ∈ job.data.lane b

theorem face (drv : Dispatch job τ) (m : v ∈ job.data.lane b)
    (org : v.eval τ = c.origin)
    (span : InnerSpan (UpperChain (edited job τ)) c.origin.1) (east : Bool) :
    ∃ w ∈ job.data.lane b, Access.Facing (floorHeap job) east v (some w) ∧
      Adjacent (upperVertices (edited job τ))
        ((if east then w else v).eval τ) ((if east then v else w).eval τ) := by
  obtain ⟨_,scan⟩ := drv.scan
  have lane := scan.contact.lane
  obtain ⟨a,d,nb⟩ := TwoPhaseEngine.Cursor.inner_neighbors lane.chain m (by rw [org]; exact span)
  have ⟨l,r⟩ := lane.pin.faces lane.cache nb
  have ⟨low,high⟩ := Refine.lane_edges lane.chain nb
  obtain ⟨i,_,_,left,right⟩ := nb
  cases east
  · exact ⟨_,List.mem_of_getElem? left,l,low⟩
  exact ⟨_,(List.take_sublist i _).subset (List.mem_of_mem_getLast? right),r,high⟩

theorem apertures (ok : (floorKeys job ++ pairIds anchor).Nodup)
    (key : (boundary anchor (!east)).line = some line) :
    let i := (boundary anchor east).addr
    let j := (boundary anchor (!east)).addr
    i ≠ j ∧ i ≠ line.addr ∧ j ≠ line.addr ∧ ∀ n ∈ [i,j,line.addr], n ∉ floorHeap job := by
  obtain ⟨_,nd,dis⟩ := List.nodup_append.mp ok
  have sub : [anchor.lo.addr,anchor.hi.addr,line.addr].Sublist (pairIds anchor) := by
    cases east <;> simp [pairIds,Border.heads,DisjointCoreFront.boundary] at key ⊢
    · exact .inr (.inl ⟨_,key,rfl⟩)
    exact .inl ⟨_,key,rfl⟩
  have free : [anchor.lo.addr,anchor.hi.addr,line.addr].Nodup := nd.sublist sub
  have off (n) (m : n ∈ [anchor.lo.addr,anchor.hi.addr,line.addr]) : n ∉ floorHeap job := by
    intro hit
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hit
    rw [floorHeap,restrictRows_lookup] at rd
    split at rd
    · exact dis _ (by assumption) _ (sub.subset m) rfl
    contradiction
  simp at free
  cases east
  · exact ⟨free.1.1,free.1.2,free.2,off⟩
  exact ⟨Ne.symm free.1.1,free.2,free.1.2,fun n m => off n (by
    simp [DisjointCoreFront.boundary] at m ⊢; tauto)⟩

theorem make_aim (pre : Preconditions job τ)
    (old : Refine.EndAt job.x b (boundary anchor (!east)))
    (org : (boundary anchor (!east)).vertex.eval τ = c.origin)
    (span : InnerSpan (UpperChain (edited job τ)) c.origin.1)
    (mem : anchor ∈ job.data.both)
    (link : (boundary anchor (!east)).line = some line)
    (kind : (boundary anchor (!east)).kind = .established) :
    ∃ next, Aim job τ east anchor line next c := by
  have prior := (old.resolve_left (fun h => Kind.noConfusion (h.2.1.symm.trans kind))).2.1.1
  have src := ArchiveNames.retained_origin pre.origin prior (by rw [org];exact c.rays.vertex)
  obtain ⟨w,mw,visit,adj⟩ := face pre.dispatch src org span east
  obtain ⟨_,scan⟩ := pre.dispatch.scan
  refine ⟨w,src,visit,link,kind,?_,mw⟩
  have probes : Wing.Setup job.data (!b) τ (floorHeap job) c (shot b (!east) anchor line w) (!east) ∧ Refine.Ends (floorHeap job) (shot b (!east) anchor line w).line := by
    obtain ⟨hd,head,apart,off⟩ := apertures (simple_ids pre.actual pre.edit mem) link
    obtain ⟨cv,⟨_,rv,ptr⟩,nb⟩ := visit
    obtain ⟨ca,_,ra,cache⟩ := nb w rfl
    cases east
    · exact ⟨⟨rfl,hd,head,apart,off,rfl,rfl,rfl,⟨_,_,rv,ptr,ra,cache⟩,cache_tag cv,cache_tag ca,
        adj,org,org⟩,cv,ca⟩
    exact ⟨⟨rfl,hd,head,apart,off,rfl,rfl,rfl,⟨_,_,rv,ptr,ra,cache⟩,cache_tag ca,cache_tag cv,
        adj,org,org⟩,ca,cv⟩

  exact ⟨surface pre.dispatch,scan.clipped.2,probes.1,probes.2⟩
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
