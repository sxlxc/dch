module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Run
public import DCH.Unified.Merger.PhysMergerFinal.Border.Side
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Columns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open SplitterFast (fastSplitter)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}

structure Reach (x : Data) (sd : Bool) (τ : Params) (j : Refine.Job S T H) (lo hi : Loc) : Prop where
  first : lo ∈ x.lane (!sd)
  last : hi ∈ x.lane (!sd)
  west : Ribbon.Exposed (x.lane (!sd)) lo
  east : Ribbon.Exposed (x.lane (!sd)) hi
  low : (lo.eval τ).1 ≤ j.a.point.1
  high : j.d.point.1 ≤ (hi.eval τ).1

structure Header (g : Heap) (z : SiteData) (lo hi : Loc) : Prop where
  site : ∃ a b, g.lookup z.addr = some (siteRow z a b (.ptr lo.addr) (.ptr hi.addr) .nil)
  low : ∃ a, g.lookup z.lo.addr = some (boundRow z.lo a)
  high : ∃ b, g.lookup z.hi.addr = some (boundRow z.hi b)

theorem Header.queue (hdr : Header g z₀ lo hi) : Worklist g [z₀] := by
  obtain ⟨⟨_,_,row⟩,⟨_,l⟩,_,r⟩ := hdr
  exact ⟨⟨_,_,_,_,_,_,row,l,r⟩,trivial⟩

theorem Reach.current (pos : Reach x sd τ j lo hi) (hdr : Header g j.z lo hi) :
    Straddles x sd τ g j := by
  obtain ⟨_,_,rd⟩ := hdr.site
  refine ⟨lo,pos.first,hi,pos.last,?_,?_,pos.low,pos.high⟩ <;> unfold field <;> rw [rd] <;> rfl

theorem Reach.available (pos : Reach x sd τ j lo hi) (hdr : Header g j.z lo hi)
    (ordered : j.a.Ordered j.d) (lane : LaneAccess x (!sd) h τ T)
    (surf : Ribbon.Surface x (!sd) h τ T H) (inj : Forward.Unique (x.lane (!sd))) :
    Forward.Available x sd h τ g j (columns (x.lane (!sd)) τ lo hi).length := by
  obtain ⟨pre,eq,hd⟩ := Forward.bounds lane pos.first pos.last pos.west pos.east
    (pos.low.trans (ordered.1.le.trans pos.high))
  obtain ⟨_,_,rd⟩ := hdr.site
  have co := Forward.corridor surf inj lo hi
  rw [eq] at co ⊢
  refine ⟨_,_,co,?_,?_,⟨⟨_,?_,pos.low⟩,_,?_,pos.high⟩,by simp⟩
  · unfold field;rw [rd,hd];rfl
  · unfold field;rw [rd];rfl
  · rw [←hd];cases pre <;> rfl
  simp [Forward.full]

structure Closed (g : Heap) (sd : Bool) (z : SiteData) : Prop where
  closed : z.closed = true
  unused : z.leftUsed = false ∧ z.rightUsed = false
  sub : Seed.Contains z.storage g
  tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

theorem Reach.ready (pos : Reach x sd τ j lo hi) (hdr : Header v.heap j.z lo hi)
    (pending : Pending x sd τ j) (lane : LaneAccess x (!sd) h τ T)
    (layout : Closed v.heap sd j.z) (flags : FlagsAt v j.z)
    (l : ReadBound x sd h v.heap j.z.lo) (r : ReadBound x sd h v.heap j.z.hi)
    (guards : Stamp.Guards τ S T H j.z) : ProbeReady x sd τ h v j := by
  obtain ⟨_,_,_,_,path⟩ := lane.pin.between lane.chain pos.first pos.last
    (pos.low.trans_lt (pending.ordered.1.trans_le pos.high))
  obtain ⟨u,w,head⟩ := hdr.site
  have len : j.z.keys.length = j.z.inner.length := by simp [pending.keys,Candidate.keys]
  obtain ⟨c,tree⟩ := layout.tree
  by_cases ne : j.z.entries ≠ []
  · have retained : Opening.Retained j.z := by
      rcases (show SplitterFast.closed _ _ _ _ _ from tree) with vac|⟨_,b,wrap⟩
      · exact (ne vac.2.1).elim
      exact ⟨b,c,wrap⟩
    refine .stamped ⟨⟨x,_,_,_,_,⟨layout.sub,⟨u,w,_,head,?_⟩,fun _ => layout.tree,?_,
      fun _ m => m.elim (l.lines _) (r.lines _),pending.plain,len,pending.lane⟩,path⟩,flags,l,r⟩
      (fun _ => guards)
    · rwa [Opening.Represents,ite_eq_left layout.closed]
    simp only [Handoff.flags,SiteData.flags,Candidate.closedCode,Candidate.openCode,
      pending.side,layout.unused.1,layout.unused.2]
  apply ProbeReady.resident
  refine resident_of_bounds (pos.current hdr) pending.ordered lane
    ⟨layout.sub,?_⟩ ⟨_,_,head⟩ flags l r
  rw [TreeAt,ite_eq_left layout.closed]
  have eq := not_ne_iff.mp ne
  have all : c = SplitterIO.allBoth j.z.entries := by
    have n : j.z.entries.length = 0 := by rw [eq];rfl
    cases c with
    | mk a b =>
      simp only [SplitterIO.allBoth,ProtectedColoring.mk.injEq]
      exact ⟨Fin.ext (by have := a.isLt;dsimp;omega),Fin.ext (by have := b.isLt;dsimp;omega)⟩
  exact all ▸ tree

end DCH.Unified.Merger.PhysMergerFinal.Border
