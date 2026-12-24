module

public import DCH.Merger.Machine.ReplaceStartArguments

/-! The site command stream costs a linear projection, two cursor
walks, and one zip. It includes the initial header. The selected
guards and both kinds of crossing pointer are obtained by traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup

open Source
open Source.Layout (Crossing)
open Reclaim (Keeps)
namespace Catalog
variable {I : Inputs} {d g : Bool} {h k b : Storage} {i j : ℕ} {ids : List ℕ} {u : Layout}
  {addr : Tagged→ℕ} {cs : List Crossing} {c : Crossing} {q : Point} {dir : ℕ}

variable {rs : List Record} {r : Record} {z : Tagged} {m : Storage}

local notation "base_" => Anchor u I dir addr h
local notation "row_" => ArchiveRow h I u.owned u.room dir addr
local notation "stations_" => ((fun q => u.room q true) '' (I.points : Set Point))

variable {fs : List (Point × ℕ)} {xs : List Cell}

local notation "book_" => Book u I d dir addr h rs fs
local notation "key_" g:max y:max => guardOf g (selected fs) (ownerMap rs) y
local notation "side_" => List.toFinset (Inputs.side I (!d))
variable {y z' : SiteKey} {f : Bool}

variable {ks : List SiteKey} {ys : List (Point × ℕ)} {es : List Record}

variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {lo hi : SiteEnd S T G} {s : Sites tab lo hi}
local notation "E" => SiteEnd S T G
local notation "lookup_" => guardOf d (selected fs) (ownerMap rs)
local notation "marks_" => publicEvent (ownerMap rs)
local notation "front_" => faceMap rs d

structure Covered (I : Inputs) (d : Bool) (rs : List Record) (s : Sites tab lo hi) : Prop where
  source : S=(I.side (!d)).toFinset
  sequence : rs.map Record.point=requested s
  events : ∀e : EdgeEquality S T G,finiteTag e.point∈finiteTags I

theorem Covered.register (c : Covered I d rs s) (x : E) :
    registered I d (ownerKey x) := by
  cases x with
  | selected w =>
    change w.origin∈(I.side (!d)).toFinset
    rw [←c.source]
    exact upperVertices_subset _ w.rays.vertex
  | equality e => exact c.events e

theorem Covered.registered_keys (c : Covered I d rs s) (m : y∈input s) :
    registered I d y := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact c.register x

theorem header_keys (s : Sites tab lo hi) (faces : Point→EndRow) :
    (header s faces).map Draft.key=input s := by
  rw [header,List.map_cons,draft_keys]
  rfl

theorem header_length (s : Sites tab lo hi) (faces : Point→EndRow) :
    (header s faces).length=s.records.length+1 := by
  rw [header,List.length_cons,draft_count]

theorem Book.once (a : book_) (c : Covered I d rs s) :
    ((header s (front_)).map (fun r => key_ d (Draft.key r))).Nodup := by
  have clean : (input s).Nodup := (increasing s).imp (fun h e =>
    h.ne (congrArg (fun x => (position x).1) e))
  rw [show (fun r => key_ d (Draft.key r))=(lookup_) ∘ Draft.key from rfl,←List.map_map,header_keys]
  apply (List.nodup_map_iff_inj_on clean).mpr
  exact fun _ m _ n eq => a.unique (c.registered_keys m) (c.registered_keys n) eq

/-- The first pass tests each band and copies its right key and
a direction bit. The last pass reads the current and previous ports,
writes four arguments into a work item and advances both lists. -/
def commands (d : Bool) (fs : List (Point × ℕ)) (rs : List Record) (s : Sites tab lo hi) :
    TimeM ℕ (List GuardArgs) := do
  TimeM.tick (11*(s.records.length+1)+1)
  let ps ← ports d fs rs (input s)
  TimeM.tick (18*(flags s).length+13)
  pure (marshal ps (flags s))

variable (d fs rs) in
theorem commands_time (s : Sites tab lo hi) :
    (commands d fs rs s).time≤45*s.records.length+8*fs.length+42 := by
  have visits := ports_time d fs rs (input s)
  have len : (input s).length=s.records.length+1 := by rw [input,List.length_map,List.length_cons]
  rw [commands,TimeM.time_bind,TimeM.time_tick,TimeM.time_bind,TimeM.time_bind,TimeM.time_tick,
    TimeM.time_pure,flags_length]
  omega

theorem Book.command (a : book_) (c : Covered I d rs s) :
    (commands d fs rs s).ret=(header s (front_)).map (Draft.args (lookup_) (marks_)) := by
  have walk := resolve a.active.data d fs (increasing s)
    (a.choice.increasing a.active.anchor.legal) (List.Subset.refl rs)
    (fun _ m => a.choice.present (c.registered_keys m)) c.sequence
  rw [commands,TimeM.ret_bind,TimeM.ret_bind,TimeM.ret_bind,TimeM.ret_pure,walk,marshal_spec]

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
