module

public import DCH.Merger.Machine.ReplaceTurnVisible
public import DCH.Merger.Machine.ReplaceTurnReturn
public import DCH.Merger.Machine.ReplaceStartCall

/-! The same two input threads carry the turn. Both cut stores, contact slots, labels and candidate tables are retained. The stationary tape is a view of the new stationary thread. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

def layout (s : SourceImage I) : Layout :=
  ⟨s.root,s.l,s.r,s.A,s.B,s.es,s.room⟩

theorem sources {s : SourceImage I} (ok : s.links) : Paths (layout s) I s.heap := by
  have rooms (q) (m : q∈(layout s).coords) :
      Slots s.heap ((layout s).locateAt q) (s.room q) (s.atlas.data q) := by
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp mc with left|right
    · exact ok.arcs.slots false c left
    · exact ok.arcs.slots true c right
  exact ⟨⟨ok.ready,ok.private_,ok.unique,ok.incoming,ok.hidden,ok.shown⟩,
    fun q m => (rooms _ m).first,fun q m => (rooms _ m).second⟩

theorem source_thread (b : u.Primary I h) (d : Bool) :
    Thread h (headers u.l u.r d) (u.source d) ∧ ((u.source d).map Cell.addr).Nodup := by
  obtain ⟨_,t⟩ := b.ready
  have sep := t.shells
  rw [Alignment.addresses,List.map_append,List.nodup_append] at sep
  cases d
  · exact ⟨t.roots.leftSource,sep.1⟩
  · exact ⟨t.roots.rightSource,sep.2.1⟩

structure Lane where
  store : CutStore
  tags : Point → EdgeNames
  ports : SourceFace.Slots

structure Lane.Valid (v : Lane) (xs : List Cell) (U : Finset Point) (G : Finset Shortcut) : Prop where
  guard : v.store.Rep U G
  tags : ∀p∈UpperChain (discretize U G),NamesAt xs p (v.tags p)
  contacts : PortIndex xs U G v.ports

structure Panel (I : Inputs) (d : Bool) where
  base : Layout
  heap : Storage
  table : CandidateTable (I.side (!d)).toFinset
  other : CandidateTable (I.side d).toFinset
  G : Finset Shortcut
  K : Finset Shortcut
  low : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G
  high : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G
  main : Sites table low high
  back : Opposite (K:=K) other main.bands
  moving : Lane
  fixed : Lane

namespace Panel
variable (a : Panel I d)

def phi (csp : ℕ) := Startup.phi (I:=I) (d:=d) a.main a.back csp
def loc := a.base.locateAt

structure Valid : Prop where
  paths : Paths a.base I a.heap
  ready : Exchange.Ready a.main a.back
  moving : a.moving.Valid (a.base.source d) V a.G
  fixed : a.fixed.Valid (a.base.source (!d)) S a.K

variable {a}

theorem Valid.legal (ok : a.Valid) : I.Legal := by
  obtain ⟨_,t⟩ := ok.paths.primary.ready
  exact t.legal

theorem Valid.volume (ok : a.Valid) : ArchiveSpace.volume a.main a.back≤12*(N) :=
  (ok.ready.space 125).1.trans (Nat.mul_le_mul_left _ (source_count I d))

theorem Valid.tape (ok : a.Valid) :
    ∃t : EdgeTape (UpperChain S) EdgeLabels,AtSource a.heap (a.base.source (!d)) t ∧
    OriginTape (a.base.source (!d)) t :=
  from_source (source_thread ok.paths.primary (!d)).1
    ((ok.paths.primary.points _).trans (ok.legal.side_canonical _))

end Panel

end Switch

end DCH.Merger.Physical.PaperReplace
