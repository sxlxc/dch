module

public import DCH.Merger.Machine.ReplaceStartDrafts

/-! Compose the paired cursor walk with the native row emitter and
the stamp loop. The charge includes the three register initializations
between the loops and the header row. -/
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

variable {first : SiteRow} {tail : List SiteRow} {t out : Mem} {st : Stamps}
local notation "drafts_" => header s (faceMap rs d)
local notation "write_" => Writer.run h (TimeM.ret (commands d fs rs s))
local notation "sheet_" => Writer.Output.StampsReady h ((fun q => u.room q true) '' (I.points : Set Point))
  (guardOf d (selected fs) (ownerMap rs)) (publicEvent (ownerMap rs)) (header s (faceMap rs d))

def time (h : Storage) (d : Bool) (fs : List (Point × ℕ)) (rs : List Record) (s : Sites tab lo hi) :=
  (commands d fs rs s).time+(Writer.run h (commands d fs rs s).ret).time+3+
    Writer.stampTime (s.records.length+1)

def directoryRate := 45+Writer.stepCost+(stampNext.cost+2)+9

theorem Book.install (a : book_) (c : Covered I d rs s) :
    ∃first tail st out,sheet_ (write_).ret out (first::tail) st := by
  have data : ∀v∈drafts_,Draft.Ready h stations_ (marks_) v := fun _ m => a.ready c m
  have known : ∀v∈drafts_,key_ d (Draft.key v)∈h.keys :=
    fun _ m => (a.guard (c.known m) d).1.live
  obtain ⟨xs,st,p⟩ := Writer.emit h (drafts_) data a.active.anchor.reserved known
  obtain ⟨o,run⟩ := p.publish (a.once c)
  rw [a.command c]
  cases xs with
  | nil => cases p.built.ends
  | cons x xs => exact ⟨x,xs,st,o,run⟩

theorem Book.time (a : book_) (c : Covered I d rs s) :
    Catalog.time h d fs rs s≤directoryRate*(s.records.length+1)+8*fs.length := by
  have args := commands_time (d:=d) (fs:=fs) (rs:=rs) s
  rw [Catalog.time,Writer.time,a.command c,List.length_map,header_length,
    Writer.stampTime,directoryRate]
  simp only [Nat.add_mul]
  omega

theorem Book.used (a : book_) (c : Covered I d rs s)
    (run : sheet_ t out (first::tail) st) :
    ∀i∈st.map Prod.snd,row_ i := by
  rw [run.built.owners]
  intro i m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact (a.guard (c.known mv) d).1

theorem Book.physical (a : book_) (c : Covered I d rs s)
    (run : sheet_ t out (first::tail) st) :
    Book u I d dir addr out.heap rs fs ∧
    (∀i∈first.addr::tail.map SiteRow.addr,ArchiveRow out.heap I u.owned u.room dir addr i) ∧
    OwnerLayout I d first.addr tail (selected fs) (ownerMap rs) := by
  have grown := a.extend run.space
  have fresh : ∀i∈st.map Prod.snd,ArchiveRow t.heap I u.owned u.room dir addr i :=
    fun _ m => preserved (a.used c run _ m) (base_live run.space (a.used c run _ m).live)
  refine ⟨grown.stamp run.installed fresh,?_,?_,?_⟩
  · intro i m
    exact preserved (a.active.anchor.new run.space m)
      (run.installed.1 ▸ run.space.listed i m)
  · intro key m g hit
    exact separate_nodes run.space _ hit (a.guard m g).1.live
  · exact fun _ m _ n _ _ eq => a.unique m n eq

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
