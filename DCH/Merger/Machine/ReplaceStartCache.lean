module

public import DCH.Merger.Machine.ReplaceStartRoutes

/-! The sweep establishes the full lost-equality cache, including
the null half of every absence test. The other orientation's fields
are still blank. Only reachable shells occur in the write log. -/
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

variable {start : ℕ} {v : SiteRow}
local notation "board_" => Board u I d dir addr rs fs s h start tail
local notation "rooms_" => (fun q => u.room q true)
local notation "rowFor_" => (fun e : EdgeEquality S T G => faceMap rs d (EdgeEquality.point e))
local notation "log_" => logOf (fun e => faceMap rs d (EdgeEquality.point e)) s

def logs (s : Sites tab lo hi) (rs : List Record) (d g : Bool) : Log :=
  if g=d then logOf (fun e => faceMap rs d e.point) s else []

def slots (s : Sites tab lo hi) (rs : List Record) (d g : Bool) := cacheSlot (logs s rs d g)

theorem Board.facing (p : board_) (target : T=(I.side d).toFinset) (e : EdgeEquality S T G) :
    Facing e (faceMap rs d e.point).pair := by
  have src := p.covered.source
  subst S T
  exact p.book.active.data.facing e (p.covered.events e)

theorem Board.cache (p : board_) (target : T=(I.side d).toFinset)
    {room : Point→ℕ} (heap : k=patch room d false tail h)
    (map_ : ∀q∈I.points,room q=u.room q true) :
    Cache k I.points rooms_ d (log_) := by
  have a := p.book.active.anchor
  have live (q : Point) (m : q∈I.points) : room q∈h.keys := by
    rw [map_ q m]
    exact a.room (a.primary.coordinates.mpr m) true
  have apart (q : Point) (m : q∈I.points) :
      ∀w∈LostEquality.rows (fun e => ((rowFor_) e).pair) s,room w.pivot=room q → w.pivot=q := by
    intro w mw eq
    have at_ : w.pivot∈I.points := by
      have hit := writer_mem (row:=rowFor_) (ss:=s) (p.facing target) mw
      rw [←side_union I d]
      exact Finset.mem_union_left _ ((congrArg (fun Z => w.pivot∈Z) target).mp hit)
    rw [map_ _ at_,map_ _ m] at eq
    exact (a.primary.unique _ (a.primary.coordinates.mpr at_) _ (a.primary.coordinates.mpr m) _ _ eq).1
  have effect := p.image.effect (fun e => columns rs d e.point) (p.facing target)
    h I.points room d false live apart
  rw [←heap] at effect
  intro q m g
  have result := effect q m g
  rw [map_ _ m] at result
  exact ⟨result.1,fun no => (result.2 no).trans (p.book.active.blank _ (a.primary.coordinates.mpr m) d g)⟩

theorem Board.fields (p : board_) (target : T=(I.side d).toFinset)
    {room : Point→ℕ} (heap : k=patch room d false tail h)
    (map_ : ∀q∈I.points,room q=u.room q true) :
    EqualityFields k u.room (slots s rs d) u.source := by
  have known := p.cache target heap map_
  have a := p.book.active.anchor
  have cache : ∀g,Cache k I.points rooms_ g (logs s rs d g) := by
    intro g
    unfold logs
    split
    next yes => subst g;exact known
    next no =>
      have orient : g=(!d) := Bool.eq_not_of_ne no
      subst g
      intro q m right
      refine ⟨fun _ mem => (by cases mem),fun _ => ?_⟩
      rw [heap,patch_other p.image (fun e => columns rs d e.point)]
      exact p.book.active.blank _ (a.primary.coordinates.mpr m) _ _
  exact Cache.fields (room:=u.room) cache u.source (fun _ _ m => a.member m)

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
