module

public import DCH.Merger.Machine.ReplaceStartHoused

/-! End of the site initialization program. The cache cursor comes
from field one of the header saved by the emitter. The relation records
both native traversals, including their time and peak bounds. -/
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

variable {G : Finset Shortcut} {tab : CandidateTable (I.side (!d)).toFinset}
  {lo hi : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {s : Sites tab lo hi} {start : ℕ} {tail : List SiteRow}
  {first : SiteRow} {t out : Mem} {st : Stamps}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "board_" => Board u I d dir addr rs fs s h start tail
local notation "keep_" => Frame ((fun q => u.room q true) '' (I.points : Set Point)) h k
local notation "owners_" => ownerMap rs
local notation "faces_" => faceMap rs d
local notation "index_" => selected fs
local notation "run_" => Writer.run h (TimeM.ret (commands d fs rs s))
local notation "output_" => Writer.Output.StampsReady h ((fun q => u.room q true) '' (I.points : Set Point))
  (guardOf d (selected fs) (ownerMap rs)) (publicEvent (ownerMap rs)) (header s (faceMap rs d))

def cursor (h : Storage) : Word → Word
  | .ptr i => (read h i 1).getD .nil
  | _ => .nil

structure Result where
  directory : Mem
  result : Mem

variable {ans : Result}

structure Runs (d : Bool) (h : Storage) (args : List GuardArgs) (n : ℕ) (ans : Result) : Prop where
  write : Writer.Executes h args (Writer.run h args).ret
  publish : publishSites.Runs (Writer.prepare (Writer.run h args).ret)
    ans.directory (Writer.stampTime (n+1)) (Writer.run h args).ret.size
  cache : (sweep d false).Runs
    (prepareSweep ans.directory.heap (cursor ans.directory.heap ((Writer.run h args).ret.reg 52)))
    ans.result (63*n+4) ans.directory.size

def finishTime (d : Bool) (h : Storage) (fs : List (Point × ℕ)) (rs : List Record) (s : Sites tab lo hi) :=
  time h d fs rs s+6+(63*s.records.length+4)

structure Returned (s : Sites tab lo hi) (u : Layout) (dir : ℕ) (addr : Tagged→ℕ)
    (h : Storage) (rs : List Record) (fs : List (Point × ℕ)) (ans : Result)
    (start : ℕ) (tail : List SiteRow) (atlas : Atlas I u.source) : Prop where
  head : (Writer.run h (commands d fs rs s).ret).ret.reg 52=.ptr start
  ready : Housed (packImage (I:=I) (d:=d) s u ans.result.heap dir addr rs atlas)
    d s start tail (selected fs) (ownerMap rs) (faceMap rs d)
  cardinal : tail.length=s.records.length
  directory : ans.directory.size=h.keys.card+(s.records.length+1)
  footprint : ans.result.size=ans.directory.size
  peak : (Writer.run h (commands d fs rs s).ret).ret.size=ans.directory.size

theorem Book.finish (a : book_) (c : Covered I d rs s)
    (inner : InteriorDomain S V lo.point hi.point)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V)) :
    ∃ans start tail atlas,
      Runs d h (commands d fs rs s).ret s.records.length ans ∧
      Returned (I:=I) (d:=d) s u dir addr h rs fs ans start tail atlas := by
  obtain ⟨first,tail,st,mid,call⟩ := a.install c
  obtain ⟨p,size⟩ := a.board c call
  obtain ⟨last,room,walk,heap,fr,map_⟩ := p.walk
  obtain ⟨atlas,done⟩ := p.housed inner cuts heap fr map_
  have saved : (run_).ret.reg 52=.ptr first.addr := call.top
  have step : cursor mid.heap ((run_).ret.reg 52)=rowHead tail := by
    rw [saved,cursor,p.directory.initial]
    rfl
  have length := p.image.length_eq
  have code : Writer.Executes h (commands d fs rs s).ret (run_).ret := by
    have printed := call.executes
    rw [←a.command c] at printed
    exact printed
  have pub := call.publish
  rw [header_length] at pub
  rw [←step,length] at walk
  exact ⟨⟨mid,last⟩,first.addr,tail,atlas,⟨code,pub,walk⟩,
    saved,done,length,size,congrArg Finset.card fr.keys,congrArg Finset.card call.installed.1.symm⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
