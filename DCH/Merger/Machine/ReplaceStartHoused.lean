module

public import DCH.Merger.Machine.ReplaceStartAfter

/-! The publication and cache passes discharge Housed, including
the archive separation invariants used during the next reclaiming edit. -/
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

theorem Active.still (a : Active u I d dir addr h rs) (change : Carry u I dir addr h k)
    {z : Tagged} (m : z∈finiteTags I) : ((owners_) z.point).Active k := by
  obtain ⟨p,priv⟩ := a.available m
  have root := change.root _ (Finset.mem_filter.mp m).1
  rw [←a.data.located m] at root
  exact ⟨⟨root.trans p.stored.root,
    (change.record _ (priv false) 3 (by decide)).trans p.stored.second,
    change.old p.stored.live,p.stored.distinct⟩,
    fun g => (change.record _ (priv g) 0 (by decide)).trans (p.clear g)⟩

theorem Board.registry (p : board_) (change : Carry u I dir addr h k) :
    ArchiveRows k I d u.root u.l u.r u.A u.B u.es u.room dir addr G start tail
      index_ owners_ faces_ := by
  have a := p.book.active
  exact ⟨change.row (p.fresh _ List.mem_cons_self),
    fun _ m => change.row (p.fresh _ (.tail _ (List.mem_map_of_mem m))),
    fun _ m => a.data.located m,fun _ m => a.still change m,
    fun _ m g => change.row ((a.available m).2 g),
    fun _ m => change.row (p.book.guard m d).1,
    fun _ m => (change.record _ (p.book.guard m d).1 0 (by decide)).trans (p.book.guard m d).2,
    fun _ m => p.layout.off _ m d,fun _ m _ n => p.layout.unique _ m _ n d d,
    columns rs d,p.facing rfl,
    fun _ m => change.face (a.face m).2.1 (a.face m).1,
    fun _ m => change.row (a.face m).2.1,fun _ m => (a.face m).2.2⟩

def packImage (s : Sites tab lo hi) (u : Layout) (h : Storage) (dir : ℕ) (addr : Tagged→ℕ)
    (rs : List Record) (atlas : Atlas I u.source) : SourceImage I :=
  ⟨h,u.root,u.l,u.r,u.A,u.B,u.es,u.room,dir,addr,fun _ => none,atlas,slots s rs d⟩

theorem Board.housed (p : board_) (inner : InteriorDomain S V lo.point hi.point)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V))
    {room : Point→ℕ} (heap : k=patch room d false tail h) (fr : keep_)
    (at_ : ∀q∈I.points,room q=u.room q true) :
    ∃atlas : Atlas I u.source,Housed (packImage (I:=I) (d:=d) s u k dir addr rs atlas) d s
      start tail index_ owners_ faces_ := by
  obtain ⟨anchored,carry⟩ := p.book.active.anchor.after fr
  obtain ⟨atlas,links⟩ := anchored.links
  exact ⟨atlas,rfl,links,p.fields rfl heap at_,p.registry carry,p.layout,
    p.marked fr (p.cache rfl heap at_),inner,cuts⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
