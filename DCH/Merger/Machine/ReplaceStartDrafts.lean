module

public import DCH.Merger.Machine.ReplaceStartStampRows

/-! Recover every face, crossing reference and guard address
required by the marked site emitter, including the two boundary sites. -/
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

variable {v : Draft} {x w : EndRow}

theorem draft_ends (s : Sites tab lo hi) (faces : Point→EndRow)
    (m : v∈drafts faces s) (hit : v.ends=some (x,w)) :
    ∃e f : EdgeEquality S T G,faces e.point=x ∧ faces f.point=w := by
  induction s with
  | done => cases m
  | step cell _ ih =>
    rcases List.mem_cons.mp m with rfl|n
    · cases cell with
      | forward => cases hit
      | reverse e f => exact ⟨e,f,Prod.mk.inj (Option.some.inj hit)⟩
    · exact ih n

theorem Covered.ends (c : Covered I d rs s) (m : v∈header s (front_))
    (hit : v.ends=some (x,w)) :
    ∃p q,finiteTag p∈finiteTags I ∧ finiteTag q∈finiteTags I ∧
      faceMap rs d p=x ∧ faceMap rs d q=w := by
  rcases List.mem_cons.mp m with rfl|n
  · cases hit
  obtain ⟨e,f,h⟩ := draft_ends s _ n hit
  exact ⟨_,_,c.events e,c.events f,h⟩

theorem Anchor.reserved (a : base_) : ∀i∈stations_,i∈h.keys := by
  rintro _ ⟨p,m,rfl⟩
  exact a.room (a.primary.coordinates.mpr m) true

theorem outside (saved : row_ i) : i∉stations_ := by
  rintro ⟨q,m,eq⟩
  exact saved.apart q m true eq

theorem Book.crossing (a : book_) (m : finiteTag q∈finiteTags I) :
    ((marks_) q).addr∉stations_ ∧
    Column h (((marks_) q).addr,((marks_) q).column) ∧ RefAt h ((marks_) q).addr := by
  have loc : (ownerMap rs q).publicId=addr (finiteTag q) := a.active.data.located m
  change (ownerMap rs q).publicId∉_ ∧ Column h ((ownerMap rs q).publicId,q.1) ∧
    RefAt h (ownerMap rs q).publicId
  rw [loc]
  have adm := a.active.anchor
  have issued := (Finset.mem_filter.mp m).1
  obtain ⟨_,rep⟩ := adm.links
  refine ⟨?_,rep.events.finite.column _ issued rfl,none,adm.next _ issued⟩
  rintro ⟨p,mp,eq⟩
  exact (adm.event issued).2.2.2 p mp true eq

theorem Covered.known (c : Covered I d rs s) (m : v∈header s (front_)) :
    registered I d v.key := by
  apply c.registered_keys
  rw [←header_keys s (front_)]
  exact List.mem_map_of_mem m

theorem Book.ready (a : book_) (c : Covered I d rs s)
    (m : v∈header s (front_)) : Draft.Ready h stations_ (marks_) v := by
  have checked (p) (n : p∈crossingOf v.key) : finiteTag p∈finiteTags I := by
    have z := c.known m
    cases k : v.key with
    | inl => rw [k] at n; cases n
    | inr q =>
      rw [k] at n z
      obtain rfl : q=p := Option.some.inj n
      exact z
  refine ⟨?_,fun p n => ⟨(a.crossing (checked p n)).1,(a.crossing (checked p n)).2.1⟩,
    fun _ n => (a.crossing (checked _ n)).2.2⟩
  intro x y hit
  obtain ⟨p,q,l,r,rfl,rfl⟩ := c.ends m hit
  exact ⟨(a.active.face l).1,(a.active.face r).1⟩

end Catalog

end Startup

end DCH.Merger.Physical.PaperReplace
