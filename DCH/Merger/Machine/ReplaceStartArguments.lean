module

public import DCH.Merger.Machine.ReplaceStartResolve

/-! Build the four arguments of each site allocation. A reverse
band uses both incident private face pointers. A forward band and the
initial header use two null words. The end guards are resolved once. -/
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

def input (s : Sites tab lo hi) := (lo::s.records).map ownerKey

def requested (s : Sites tab lo hi) := (input s).filterMap crossingOf

theorem located (e : E) : position (ownerKey e)=e.point := by cases e <;> rfl

theorem increasing (s : Sites tab lo hi) :
    (input s).Pairwise (fun a b => (position a).1<(position b).1) := by
  unfold input
  apply List.pairwise_map.mpr
  apply s.sorted_entries.imp
  intro a b ord
  rw [located,located]
  exact ord.1

theorem requested_eq (s : Sites tab lo hi) :
    requested s=((lo::s.records).flatMap siteContact).map EdgeEquality.point := by
  unfold requested input
  generalize lo::s.records=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons,ownerKey,siteContact,crossingOf,ih]

def flags : {lo hi : E} → Sites tab lo hi → List Bool
  | _,_,.done _ => []
  | _,_,.step (.forward ..) tail => false::flags tail
  | _,_,.step (.reverse ..) tail => true::flags tail

theorem flags_length (s : Sites tab lo hi) : (flags s).length=s.records.length := by
  induction s with
  | done => rfl
  | step c tail ih => cases c <;> simp [flags,Sites.records,ih]

def args (l r : EndPort) (rev : Bool) : GuardArgs :=
  ⟨if rev then l.face else .nil,if rev then r.face else .nil,r.guard,r.tag⟩

def encode (l : EndPort) : List EndPort → List Bool → List GuardArgs
  | r::rs,b::bs => args l r b::encode r rs bs
  | _,_ => []

def marshal (ps : List EndPort) (flags : List Bool) :=
  match ps with
  | [] => []
  | p::tail => args p p false::encode p tail flags

def header (s : Sites tab lo hi) (faces : Point→EndRow) : List Draft :=
  ⟨ownerKey lo,none⟩::drafts faces s

variable (d fs rs) in
theorem single_spec (a b : E) :
    args (port d fs rs (ownerKey a)) (port d fs rs (ownerKey b)) false=
      Draft.args (lookup_) (marks_) ⟨ownerKey b,none⟩ := by cases b <;> rfl

variable (d fs rs) in
theorem encode_spec
    (s : Sites tab lo hi) :
    encode (port d fs rs (ownerKey lo)) ((s.records.map ownerKey).map (port d fs rs)) (flags s)=
      (drafts (front_) s).map (Draft.args (lookup_) (marks_)) := by
  induction s with
  | done => rfl
  | @step a b c cell tail ih =>
    cases cell with
    | forward x y arc ok width =>
      rw [Sites.records,List.map_cons,List.map_cons,flags,encode,ih,drafts,List.map_cons]
      rw [single_spec];rfl
    | reverse =>
      rw [Sites.records,List.map_cons,List.map_cons,flags,encode,ih,drafts,List.map_cons]
      rfl

variable (d fs rs) in
theorem marshal_spec (s : Sites tab lo hi) :
    marshal ((input s).map (port d fs rs)) (flags s)=
      (header s (front_)).map (Draft.args (lookup_) (marks_)) := by
  rw [input,List.map_cons,List.map_cons,marshal,encode_spec,header,List.map_cons]
  rw [single_spec]

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
