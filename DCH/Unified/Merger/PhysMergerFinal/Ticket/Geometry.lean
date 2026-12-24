module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Publication
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Columns
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Transverse
import Mathlib.Tactic

/-! Each reverse equality selects the left and right incident edges by their slope order. Consequently the wired search contacts are canonical owners. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open DCH.Unified.Merger.PhysMergerFinal.CrossingWire (Edges JobSpec)
variable {div : Heap} {wire : Edges} {mark : Bool × EventAt w τ}
  {point : CrossingWire.Item} {l r : Loc}

theorem order_of_end {S T : Finset Point} {H : Finset Shortcut}
    {bs : List (SiteBand S T H)} {e : EdgeEquality S T H} {f : EdgeEquality T S ∅}
    (rep : Second.Repaired bs) (mem : (east,e) ∈ bs.reverse.flatMap ends)
    (same : f.point = e.point) : slopeOrder east e f := by
  obtain ⟨a,ma,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨ok,_,width,_⟩ := rep.tiling.restrictions _ (List.mem_reverse.mp ma)
  refine transverse e f same rep.geometry.cuts rep.geometry.roofSite.clipped width ?_
    (within m ok width).2
  cases a with
  | ordinary => contradiction
  | reversed x y =>
    rcases List.mem_append.mp m with high|low
    · cases y with
      | cut => contradiction
      | equality => cases List.mem_singleton.mp high; rfl
    cases x with
    | cut => contradiction
    | equality => cases List.mem_singleton.mp low; rfl

theorem Output.geometry (a : Output w τ s v es bands events div)
    (rep : Second.Repaired bands) (pub : Published w div point.event point.edges)
    (m : point.event ∈ Emit.collect events []) (ok : OppositeEnds point τ l r) :
    CrossingWire.Geometry point.edges τ (painted τ J G) l r ∧
    ∀ i, OwnerRec.canonical τ (painted τ J G)
      ⟨i,l,r,point.edges.source,point.edges.target⟩ := by
  obtain ⟨⟨d,e⟩,mem,stamp⟩ := a.collected_at m
  obtain ⟨q,hit,eq,key⟩ := pub.identify stamp
  change Found w τ d e q at hit
  change point.edges = edges d q at eq
  obtain ⟨c,same,slope⟩ : ∃ c : EdgeEquality (edited w τ) (oldInner w τ) ∅,
      c.point = e.point ∧ slopeOrder d e c := by
    rcases mem with mem|ext
    · obtain ⟨c,same⟩ := swap rep (column_range rep.tiling mem)
      exact ⟨c,same,order_of_end rep mem same⟩
    exact ext.2
  have side := (lane_side (w.post.lanes _) hit.first.1).1
  have opposite := (lane_side (w.post.lanes _) hit.second.1).1
  obtain ⟨match_,other,lo,hi⟩ := ok
  rw [eq] at match_ ⊢
  rw [key,hit.column.2] at lo hi
  exact ⟨wire_geometry e c same rep.geometry.cuts side opposite hit.left hit.right
    hit.facing hit.along match_ lo hi,
    wire_canonical e c same side opposite hit.left hit.right hit.facing hit.along
      match_ other lo hi slope⟩

open Refinement
open Refresh (Parcel)
variable {cursor : CursorMem} {a : Enclosed w cursor} {target : RunMem} {elapsed : ℕ}
  {pool : Finset Point} {entries : Entries}

/-- Physical job fields are chosen once for the entire filter. -/
theorem published_spec
    (all : ∀ᶠ τ in levels, ∃ p : First a target elapsed τ,
      Output w τ (active (arena target)) v p.entries
        (Parcel.assemble p.pass.plans p.reports) events div)
    (valid : ∀ item ∈ events, ∃ base, Schedule.Valid base pool entries item)
    (located : ∀ᶠ τ in levels, ∀ item ∈ events, Bridge.Located w.data item τ)
    (pub : Published w div point.event point.edges)
    (m : point.event ∈ Emit.collect events []) :
    ∃ spec : JobSpec w.data point, ∀ᶠ τ in levels,
      CrossingWire.Geometry point.edges τ (painted τ J G) spec.left spec.right ∧
      ∀ i, OwnerRec.canonical τ (painted τ J G)
        ⟨i,spec.left,spec.right,point.edges.source,point.edges.target⟩ := by
  obtain ⟨item,mem,ys,eq⟩ := from_collect m
  obtain ⟨_,search⟩ := valid _ mem
  have ready : ∀ᶠ τ in levels, Bridge.Located w.data point.event τ := by
    rw [eq]
    exact located.mono fun _ h => relink_located (h item mem) ys
  obtain ⟨src,dst,left,right⟩ := pub.ends
  obtain ⟨spec,order⟩ := fixed_job (z:=point) w.post.lanes w.post.tagged src dst left right
    (eq.symm ▸ relink_valid search ys) ready
  refine ⟨spec,?_⟩
  filter_upwards [all,order] with τ first ok
  obtain ⟨p,out⟩ := first
  exact out.geometry (Refresh.stack p.pass.ctx p.pass.aligned p.ordered.sweep.reports).repaired
    pub m ok


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
