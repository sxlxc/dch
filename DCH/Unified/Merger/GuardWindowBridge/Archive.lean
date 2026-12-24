module

public import DCH.Unified.Merger.GuardWindowBridge.Columns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open MergerCharges Historical Overlay TreeSplitter GuardIndex

/-- Retain the actual tiling and its handles when projecting Complete. -/
structure Archive (S V T : Finset Point) (I : Inputs) (moved events : Finset Point) where
  cuts : Finset Shortcut
  lo : ℝ
  hi : ℝ
  raw : List (SiteBand S T cuts)
  tile : SiteBand.Tiling (discretize T cuts) lo hi raw
  handles : events = Queue.labels I moved raw
  a : Finset Point
  b : Finset Point
  limit : ℕ
  u : MergerCharges.Publication
  stats : u.raw = raw.length
  passes : Passes S V T a b limit u

section
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
    {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
    {a b i j : SiteEnd S V G} {all : Sites table a b} {s : all.Local i j}
    {prior : Opposite (K:=K) oldTab all.bands}
    {arr : ColumnArray (UpperChain (discretize T G))} {back : ColumnArray (UpperChain T)}
    {limit : ℕ}

theorem from_complete (run : s.Complete v prior arr back rows l r factor limit)
    (I : Inputs) (moved : Finset Point) :
    ∃ events, ∃ h : Archive S V T I moved events,
      h.limit = limit ∧ h.a = all.selected ∧ h.b = prior.selections.image PointCertificate.origin ∧
      h.lo = i.point.1 ∧ h.hi = j.point.1 := by
  obtain ⟨_,raw,_,_,_,tile,_,_,_,rest⟩ := run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,f,b',_,_,_,_,edited,patch,rest⟩ := rest
  obtain ⟨_,_,_,_,_,_,_,bands,short,paid,kept,_⟩ := rest
  exact ⟨_,⟨G,_,_,raw,tile,rfl,all.selected,prior.selections.image PointCertificate.origin,limit,
    ⟨f.selected,b'.selections.image PointCertificate.origin,f.energy + b'.energy,
      raw.length,patch.old.localPart.live.records.length,patch.window.live.records.length,_⟩,
    rfl,kept,edited,bands,short,paid⟩,rfl,rfl,rfl,rfl,rfl⟩

end

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {d : Directory}
    {loc : LocatorTable} {events moved : Finset Point} {x : Window d I loc side p L}
local notation "J" => I.replace side p L
local notation "S" => List.toFinset (Inputs.side I (!side))
local notation "V" => List.toFinset (Inputs.side I side)
local notation "T" => List.toFinset (Inputs.side J side)
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

def Archive.old {s v t i m f} (h : Archive s v t i m f) := MergerCharges.project s v h.a h.b
def Archive.new {s v t i m f} (h : Archive s v t i m f) :=
  MergerCharges.project s t h.u.forward h.u.reverse

/-- A publication funded entirely by the directional banks and a
per-packet allowance needs no assumption about an energy difference. -/
theorem matched {c : Columns} {left right : Views.Input} {fee : ℕ}
    (h : Archive S V T I moved events)
    (funded : h.limit = 7*directional S V h.a + directional V S h.b + fee*(N))
    (fit : Fits c L.length) (a : Indexed c left x.a.spent) (b : Indexed c right x.b.spent)
    (l : x.a.w = left.window) (r : x.b.w = right.window) :
    Window.Match x h.old h.new 38 fee := by
  refine ⟨h.a,h.b,h.u,h.limit,0,fee*(N),h.passes,by rw [funded,Nat.zero_add],
    by simp,rfl,rfl,?_,?_⟩
  · rw [l];exact a.tapes fit _ (by omega)
  rw [r];exact b.tapes fit _ (by omega)

end Billing

end DCH.Unified.Merger.GuardWindowBridge
