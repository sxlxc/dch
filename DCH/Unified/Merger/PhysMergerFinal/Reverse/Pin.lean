module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Keys
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Twins
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
public import DCH.Merger.StablePartner
import Mathlib.Tactic

/-! Pin the two ends independently. An inverted turn and an inward
scan use the same reflected boundary, even when the endpoints of a
paired interval were produced at different turns. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Set
open CertRefine.PerturbBridge (guardPt wrap)
open Launch (oldInner edited family)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}

open Fusion CertRefine Contact Decode

variable {S T : Finset Point} {H L : Finset Shortcut}
  {e d : EdgeEquality S T H} {g : Heap} {z : BoundRec} {east : Bool}
  {q : Exact.Query} {s : State} {vs us : List Loc} {job : BandJob}


/-- Mirrored equality descriptors preserve both ends of the facing
edge, including the end that the cursor does not read. -/
structure Rooted (j : BandJob) (f : Heap) (x : Data) (sd : Bool) (τ : Params)
    {T S : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    (seg : HeldSegment S D tab) : Prop extends Second.Pinned.Ready j f x sd τ seg where
  first : ∀ l ∈ j.lo.line, FullLine x sd l
  last : ∀ l ∈ j.hi.line, FullLine x sd l

theorem Rooted.mono {j : BandJob} {x : Data} {sd : Bool}
    {T S : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {seg : HeldSegment S D tab} {g : Heap} (ok : Rooted j f x sd τ seg)
    (sub : CertRefine.Seed.Contains f g) : Rooted j g x sd τ seg :=
  ⟨ok.toReady.mono sub,ok.first,ok.last⟩

def FullLines (x : Data) (side : Bool) (ys : List SiteData) :=
  ∀ z ∈ ys, (∀ l ∈ z.lo.line, FullLine x side l) ∧ (∀ l ∈ z.hi.line, FullLine x side l)

/-- Match every reverse equality with the same geometric crossing. -/
def Faces (τ : Params) (east : Bool) (z : BoundRec) (e : EdgeEquality S T H) :=
  ∀ {L} (a : EdgeEquality T S L), a.point = e.point → z.matches τ east (.equality a)

theorem reflect (res : Contact.Result g east τ vs us T e s q) (i j : ℕ) :
    Faces τ east (descriptor east q i j) e := by
  intro L a same
  have adj := res.facing
  have along := Exterior.segment_column adj.2.2.1.le res.along
  rw [←same] at along
  have a₁ := a.no_vertex adj.1
  have a₂ := a.no_vertex adj.2.1
  have strict : a.point.1 ∈ Ioo (q.c.eval τ).1 (q.d.eval τ).1 :=
    ⟨lt_of_le_of_ne along.1 (by grind),lt_of_le_of_ne along.2 (by grind)⟩
  have eq := event_edge_unique upperVertex_x_injective adj a.edge .finite (x:=a.point.1)
    strict a.column
  obtain ⟨l,r⟩ := Prod.mk.inj eq
  refine ⟨rfl,?_,reflected q i,rfl,?_,?_⟩
  · cases east;exact r;exact l
  · change Adjacent _ (q.a.eval τ) (q.b.eval τ)
    rw [res.left,res.right];exact e.edge
  change a.point ∈ segment ℝ (q.a.eval τ) (q.b.eval τ)
  rw [res.left,res.right,same];exact e.along

theorem reflected_ends (proof : Seal τ e d job) :
    Faces τ false job.lo e ∧ Faces τ true job.hi d := by
  obtain ⟨s,t,g,h,q,r,xs,ys,left,right,push,one,two⟩ := proof
  obtain ⟨k,n,i,j,_,_,_,_,hi,lo,_⟩ := push.alloc
  rw [lo,hi]
  exact ⟨reflect one _ _,reflect two _ _⟩

theorem inward {side : Bool} {x : Data} {i j : ℕ} {base : Heap}
    (res : Contact.Result g east τ (x.lane side) (x.lane (!side)) T e s q)
    (shape : z = descriptor east q i j)
    (line : base.lookup i = some (lineRow (reflected q i)))
    (bound : base.lookup j = some (boundRow z)) :
    Anchor x side base east z ∧ Faces τ east z e :=
  ⟨live_mirror res shape line bound,shape.symm ▸ reflect res i j⟩

abbrev EventAt (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  EdgeEquality (oldInner w τ) (edited w τ) (family w τ)

def Context (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  Nonempty (Stage2Input τ (frontSource w.post)) ∧ Ordered w τ

theorem context (w : Work root I J K G u b flip p xs h f src out) (legal : J.Legal) :
    ∀ᶠ τ in levels, Context w τ := by
  filter_upwards [w.ordered,ordered w legal] with τ ctx keys
  obtain ⟨ctx,_⟩ := ctx
  exact ⟨⟨ctx⟩,keys⟩

variable {tab : CandidateTable (edited w τ)} {block : Block w τ tab}
  {west east' : EventAt w τ} {base : Heap}

theorem Context.roof (ctx : Context w τ)
    (first : block.a.point.1 = west.point.1) (last : block.b.point.1 = east'.point.1) :
    RoofSite (edited w τ) (oldInner w τ) (discretize (oldInner w τ) (w.x.family τ (!b)))
      (w.x.family τ (!b)) block.a.point.1 block.b.point.1 := by
  obtain ⟨sl⟩ := ctx.1
  refine RoofSite.on_domains (by rw [Finset.union_comm];exact sl.fr.gp) sl.fr.dis.symm
    (fun k mk => (sl.fr.rev k mk).shrink sl.fr.shrink Set.Subset.rfl) ?_
  intro x hx
  exact ⟨block.a.span_pair block.b hx,west.span_pair east' (by rwa [←first,←last])⟩

theorem Context.ready (ctx : Context w τ) (inc : Seed.Contains w.ext base)
    (lo : Anchor w.data (!b) base false job.lo) (hi : Anchor w.data (!b) base true job.hi)
    (left : job.lo.matches τ false (.equality block.a))
    (right : job.hi.matches τ true (.equality block.b))
    (first : block.a.point.1 = west.point.1) (last : block.b.point.1 = east'.point.1) :
    Rooted job base w.data (!b) τ block := by
  obtain ⟨sl⟩ := ctx.1
  have source := front_pinned w.post inc b
  have pin := front_pinned w.post inc (!b)
  have locs := w.post.lanes b
  have chain : ChainAt (w.data.lane b) τ (edited w τ) := sl.chains _
  have opposite : ChainAt (w.data.lane (!b)) τ (oldInner w τ) := sl.chains _
  have keys := ctx.2 block (ctx.roof first last)
  refine ⟨?_,fun _ m => (lo.2.2 _ m).2.2,fun _ m => (hi.2.2 _ m).2.2⟩
  refine Second.Pinned.Ready.of_lanes ⟨pin,opposite,
    fun _ m => ⟨(lo.2.2 _ m).1,(lo.2.2 _ m).2.1⟩,
    fun _ m => ⟨(hi.2.2 _ m).1,(hi.2.2 _ m).2.1⟩⟩ ?_ ?_ ?_ ?_ left right
    ?_ ?_ lo.2.1 hi.2.1 ?_
  · exact fun _ m => ((Contact.nodes (w.post.lanes _) m).mono inc).1
  · rwa [Bool.not_not]
  · rw [Bool.not_not]
    exact fun _ m => ((Contact.nodes locs m).mono inc).2
  · rwa [Bool.not_not]
  · exact lo.1
  · exact hi.1
  rw [Bool.not_not];exact keys

theorem Context.pair (ctx : Context w τ) (inc : Seed.Contains w.ext base)
    (lo : Anchor w.data (!b) base false job.lo) (hi : Anchor w.data (!b) base true job.hi)
    (left : Faces τ false job.lo west) (right : Faces τ true job.hi east')
    (first : block.a.point = west.point) (last : block.b.point = east'.point) :
    Rooted job base w.data (!b) τ block :=
  ctx.ready inc lo hi (left _ first) (right _ last)
    (west:=west) (east':=east') (congrArg Prod.fst first) (congrArg Prod.fst last)

theorem Context.sealed_pair (ctx : Context w τ) (inc : Seed.Contains w.ext base)
    (live : Op.live w.data (!b) base (.invert job)) (proof : Seal τ west east' job)
    (first : block.a.point = west.point) (last : block.b.point = east'.point) :
    Rooted job base w.data (!b) τ block :=
  ctx.pair inc live.1 live.2 (reflected_ends proof).1 (reflected_ends proof).2 first last

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
