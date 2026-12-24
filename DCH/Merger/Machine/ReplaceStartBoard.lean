module

public import DCH.Merger.Machine.ReplaceStartDirectoryRun

/-! The initialized directory is a linked list of physical site
records, with a separate predecessor at its left boundary. Every
site guard has its incoming row in field eight. -/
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

structure Board (u : Layout) (I : Inputs) (d : Bool) (dir : ℕ) (addr : Tagged→ℕ)
    (rs : List Record) (fs : List (Point × ℕ)) (s : Sites tab lo hi) (h : Storage)
    (start : ℕ) (tail : List SiteRow) : Prop where
  book : Book u I d dir addr h rs fs
  covered : Covered I d rs s
  layout : OwnerLayout I d start tail (selected fs) (ownerMap rs)
  fresh : ∀i∈start::tail.map SiteRow.addr,ArchiveRow h I u.owned u.room dir addr i
  unique : (start::tail.map SiteRow.addr).Nodup
  header : read h start 0=some .nil
  directory : EqualityIndex.Directory h (fun e => guardOf d (selected fs) (ownerMap rs) (ownerKey e))
    s start tail
  markers : Marks h ((fun q => u.room q true) '' (I.points : Set Point)) (publicEvent (ownerMap rs))
    (s.records.map ownerKey) tail
  ends : tail.map SiteRow.ends=(drafts (faceMap rs d) s).map Draft.ends

theorem Book.board (a : book_) (c : Covered I d rs s) (run : sheet_ t out (first::tail) st) :
    Board u I d dir addr rs fs s out.heap first.addr tail ∧
    out.heap.keys.card=h.keys.card+(s.records.length+1) := by
  obtain ⟨after,private_,off⟩ := a.physical c run
  obtain ⟨chain,marked,keys⟩ := run.result
  have ends := run.built.ends
  rw [header,List.map_cons,List.map_cons] at ends
  obtain ⟨blank,ends⟩ := List.cons.inj ends
  have init := chain.1.2.1
  rw [blank] at init
  change Keys out.heap ((drafts_).map ((lookup_) ∘ Draft.key)) _ at keys
  rw [←List.map_map,header_keys,input,List.map_map] at keys
  rw [header_keys,input,List.map_cons] at marked
  refine ⟨⟨after,c,off,private_,run.space.nodup,init,⟨keys,chain.1.1,chain.2⟩,?_,ends⟩,?_⟩
  · cases marked with | cons _ tail => exact tail
  · rw [run.installed.1,run.space.size,List.length_map,run.built.length,header_length]

variable {start : ℕ}

theorem Board.image (a : Board u I d dir addr rs fs s h start tail) :
    SiteImage (fun e => faceMap rs d e.point) s tail := draft_image _ _ a.ends

theorem Board.bound (a : Board u I d dir addr rs fs s h start tail)
    {v : SiteRow} (m : v∈tail) {x w : EndRow} (hit : v.ends=some (x,w)) :
    ∃p q,finiteTag p∈finiteTags I ∧ finiteTag q∈finiteTags I ∧
      faceMap rs d p=x ∧ faceMap rs d q=w := by
  have seen := List.mem_map_of_mem (f:=SiteRow.ends) m
  rw [a.ends] at seen
  obtain ⟨dr,md,eq⟩ := List.mem_map.mp seen
  exact a.covered.ends (v:=dr) (.tail _ md) (eq.trans hit)

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
