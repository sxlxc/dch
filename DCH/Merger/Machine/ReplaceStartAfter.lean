module

public import DCH.Merger.Machine.ReplaceStartCache

/-! The cache sweep updates only fields four through seven of the
first private rooms. In particular neither the event records nor any
of the site, guard and face addresses change. -/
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

local notation "keep_" => Frame ((fun q => u.room q true) '' (I.points : Set Point)) h k

theorem Anchor.after (a : base_) (fr : keep_) :
    Anchor u I dir addr k ∧ Carry u I dir addr h k := by
  have keep (i) (m : i∉stations_) : Keeps h k i :=
    Layout.keeps_of_reads (fun f => fr.keep _ f (.inl m))
  have pub (z) (mz : z∈I.eventSet) : Keeps h k (addr z) := by
    apply keep
    rintro ⟨p,mp,eq⟩
    exact (a.event mz).2.2.2 p mp true eq
  have master : Keeps h k dir := by
    obtain ⟨_,rep⟩ := a.links
    apply keep
    rintro ⟨p,mp,eq⟩
    exact rep.events.rays.private_ p mp true eq
  refine ⟨a.keep ⟨fun _ m => keep _ (a.owned m),master,?_,
    fun _ m f _ => (pub _ m).word f⟩,
    ⟨fr.keys ▸ Finset.Subset.refl _,fun _ m => (pub _ m).word 8,
      fun _ r f _ => fr.keep _ f (.inl (outside r))⟩⟩
  intro q m g f rule
  rcases rule with rfl|lt
  · apply fr.keep
    left
    rintro ⟨p,mp,eq⟩
    exact (by decide : true≠false)
      (a.primary.unique _ (a.primary.coordinates.mpr mp) _ m true false eq).2
  · exact fr.keep _ _ (.inr (.inl lt))

theorem after_marks {ys : List SiteKey} {xs : List SiteRow} {pub : Point→EndRow}
    (fr : keep_) (old : Marks h stations_ pub ys xs) : Marks k stations_ pub ys xs := by
  induction old with
  | nil => exact .nil
  | cons v _ ih =>
    refine .cons ⟨v.sitePrivate,(fr.keep _ _ (.inl v.sitePrivate)).trans v.publicId,?_,?_⟩ ih
    · intro q m
      obtain ⟨off,n,pos,num,den⟩ := v.crossing q m
      exact ⟨off,n,pos,(fr.keep _ 0 (.inl off)).trans num,(fr.keep _ 7 (.inl off)).trans den⟩
    · intro q m
      obtain ⟨j,e⟩ := v.next _ m
      exact ⟨j,(fr.keep _ 1 (.inr (.inl (by decide)))).trans e⟩

theorem after_keys {ids rows : List ℕ} (fr : keep_) (old : Keys h ids rows) : Keys k ids rows := by
  induction old with
  | nil => exact .nil
  | cons v _ ih => exact .cons ((fr.keep _ 8 (.inr (.inr (by decide)))).trans v) ih

theorem Board.marked (p : board_) (fr : keep_) (inc : Cache k I.points rooms_ d (log_)) :
    MarkedSites k (front_) (marks_) (lookup_) s start tail stations_ I.points u.locateAt rooms_ d := by
  have data (v) (m : v∈tail) : v.Private stations_ ∧ contents h u.locateAt rooms_ v :=
    p.data (fun _ _ => rfl) (fun _ _ => rfl) m
  have a := (p.book.active.anchor.after fr).1
  refine ⟨⟨p.image,⟨after_keys fr p.directory.names,
    (fr.keep _ 1 (.inr (.inl (by decide)))).trans p.directory.initial,
    fr.stream (fun _ m => (data _ m).1) p.directory.links⟩,p.unique,?_,inc⟩,
    (fr.keep _ 0 (.inr (.inl (by decide)))).trans p.header,after_marks fr p.markers⟩
  intro v m
  refine ⟨(data _ m).1,?_⟩
  intro x y ends e me pair mp
  obtain ⟨x,y,l,r,rfl,rfl⟩ := p.bound m ends
  have mem : pair.1∈u.source d ∧ pair.2∈u.source d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at me
    rcases me with rfl|rfl
    · exact (p.book.active.face l).2.2 _ mp
    · exact (p.book.active.face r).2.2 _ mp
  exact ⟨a.route mem.1,a.route mem.2⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
