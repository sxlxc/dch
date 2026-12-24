module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Packet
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

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


open Historical.ReverseWing
variable {a b : SiteEnd V S R} {i j : SiteEnd T S R} {dir : Bool}
  {rows : CandidateTable T}
local notation "away" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)
local notation "Ar" => HeldSegment S R oldTab
local notation "Br" => HeldSegment S R rows

open Seeding
variable {pre post mid was : List (HeldSegment S R oldTab)}
  {head tail core whole : List (HeldSegment S R rows)}
  {bands : List (SiteBand S T H)} {us : List SiteData}

variable {hist : List (Bool × SiteData)} {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R ss us view left right own}

structure Margins (w : History.Guarded τ S V T H R ss us view left right own)
    (hist : List (Bool × SiteData))
    (s : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core us) where
  west : List (HeldSegment S R (storedRows (UpperChain V) rfl))
  east : List (HeldSegment S R (storedRows (UpperChain V) rfl))
  live : List (HeldSegment S R (storedRows (UpperChain V) rfl))
  shape : s.live = west ++ (live ++ east)
  first : west.length = (inward view false w.faces.p.point).toNat
  last : east.length = (inward view true w.faces.q.point).toNat
  pre : List SiteData
  post : List SiteData
  eq : s.packet = pre ++ (stream true hist ++ post)
  low : TracedRows τ west pre
  high : TracedRows τ east post

theorem margins
    (s : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core us)
    (pos : s.position w.faces.part.before.spans w.faces.part.after.spans)
    (al : List.Forall₂ (HistoricalRow τ view R) w.faces.part.live.bands hist)
    (sub : stream true hist ⊆ us) :
    Nonempty (Margins w hist s) := by
  obtain ⟨pre,mid,post,eq,n,m,trace⟩ := right_blocks w al sub
  obtain ⟨l,r,cut,i,j⟩ := strip_interior (s.old_eq.symm.trans eq) (n.trans pos.1) (m.trans pos.2)
  have live := s.boundary
  rw [cut] at live
  obtain ⟨u,v,west,more,f⟩ := traced_split live
  obtain ⟨g,z,active,east,e⟩ := traced_split more
  have inc : g ⊆ us := by intro x mx;rw [s.source,f,e];simp [mx]
  have same := traced_unique active trace w.pair inc sub
  exact ⟨⟨l,r,mid,cut,i,j,u,z,by rw [f,e,same],west,east⟩⟩

namespace Margins
variable {s : Shell τ view w.faces.p.point w.faces.q.point w.pair.back.blocks whole core us}
    (a₀ : Margins w hist s)
include a₀

theorem closed_left (closed : inward view false w.faces.p.point = false) : a₀.pre = [] := by
  have nil : a₀.west = [] := List.length_eq_zero_iff.mp (by rw [a₀.first,closed];rfl)
  have old := a₀.low
  rw [nil] at old
  exact List.length_eq_zero_iff.mp old.length_eq.symm

theorem closed_right (closed : inward view true w.faces.q.point = false) : a₀.post = [] := by
  have nil : a₀.east = [] := List.length_eq_zero_iff.mp (by rw [a₀.last,closed];rfl)
  have old := a₀.high
  rw [nil] at old
  exact List.length_eq_zero_iff.mp old.length_eq.symm

end Margins

end DCH.Unified.Merger.PhysMergerFinal.Border
