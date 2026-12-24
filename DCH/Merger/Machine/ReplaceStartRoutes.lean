module

public import DCH.Merger.Machine.ReplaceStartBoard

/-! A sweep only dereferences represented shells. Extend the two
proof maps outside their domains by an existing point to satisfy the
total-map interface of the native traversal. -/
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

theorem Anchor.owned (a : base_) (m : i∈u.owned) : i∉stations_ := by
  rintro ⟨x,hx,eq⟩
  change u.room x true=i at eq
  exact a.primary.private_ _ (a.primary.coordinates.mpr hx) true (eq ▸ m)

theorem Anchor.entry (a : base_) (m : q∈I.points) : u.locateAt q∉stations_ :=
  a.owned (a.primary.position (a.primary.coordinates.mpr m)).1

theorem Anchor.member (a : base_) {v : Cell} (m : v∈u.source d) : v.point∈I.points :=
  a.primary.coordinates.mp (a.primary.source_mem m)

theorem Anchor.route (a : base_) {v : Cell} (m : v∈u.source d) :
    Routing h u.locateAt rooms_ v := by
  obtain ⟨_,rep⟩ := a.links
  exact rep.route (Reclaim.in_body (g:=d) m)

theorem Board.point (p : board_) : I.points.Nonempty := by
  have some_ : S.Nonempty := by
    cases lo with
    | equality e => exact ⟨_,upperVertices_subset _ e.edge.1⟩
    | selected w => exact ⟨_,upperVertices_subset _ w.rays.vertex⟩
  obtain ⟨x,m⟩ := some_
  rw [p.covered.source] at m
  rw [←side_union I (!d)]
  exact ⟨x,Finset.mem_union_left _ m⟩

theorem Board.data (p : board_) {loc room : Point→ℕ}
    (pub : ∀q∈I.points,loc q=u.locateAt q)
    (targets : ∀q∈I.points,room q=u.room q true) (m : v∈tail) :
    v.Private stations_ ∧ contents h loc room v := by
  have route {c : Cell} (m : c∈u.source d) : Routing h loc room c := by
    have a := p.book.active.anchor
    have raw := a.route m
    have hc := a.member m
    refine ⟨raw.payload,?_,?_,?_⟩
    · rw [pub _ hc];exact raw.backlink
    · rw [pub _ hc,targets _ hc];exact raw.target
    · rw [targets _ hc];exact raw.live
  constructor
  · intro x y edges
    obtain ⟨a,b,l,r,rfl,rfl⟩ := p.bound m edges
    exact ⟨outside (p.book.active.face l).2.1,outside (p.book.active.face r).2.1⟩
  · intro x y edges e me pair mp
    obtain ⟨a,b,l,r,rfl,rfl⟩ := p.bound m edges
    have mem : pair.1∈u.source d ∧ pair.2∈u.source d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at me
      rcases me with rfl|rfl
      · exact (p.book.active.face l).2.2 _ mp
      · exact (p.book.active.face r).2.2 _ mp
    exact ⟨route mem.1,route mem.2⟩

def prepareSweep (h : Storage) (head : Word) : Mem :=
  ⟨Function.update (Function.update (fun _ => .nil) 52 head) 54 (.scalar 0),h⟩

theorem Board.walk (p : board_) :
    ∃(t : Mem) (toRoom : Point→ℕ),
      (sweep d false).Runs (prepareSweep h (rowHead tail)) t (63*tail.length+4) h.keys.card ∧
      t.heap=patch toRoom d false tail h ∧ Frame stations_ h t.heap ∧
      ∀q∈I.points,toRoom q=u.room q true := by
  obtain ⟨x,m⟩ := p.point
  let at_ (q) := if q∈I.points then q else x
  let room (q) := u.room (at_ q) true
  let loc (q) := u.locateAt (at_ q)
  have within (q) : at_ q∈I.points := by unfold at_; split <;> assumption
  have pub : ∀q∈I.points,loc q=u.locateAt q := fun q m => by simp [loc,at_,m]
  have slots : ∀q∈I.points,room q=u.room q true := fun q m => by simp [room,at_,m]
  have priv (q) : room q∈stations_ := ⟨_,within q,rfl⟩
  have keep (q) : loc q∉stations_ := p.book.active.anchor.entry (within q)
  obtain ⟨t,run,heap,fr⟩ := sweep_runs (prepareSweep h (rowHead tail)) d false tail
    stations_ loc room p.directory.links priv keep (fun _ n => p.data pub slots n) rfl rfl rfl
  exact ⟨t,room,run,heap,fr,slots⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
