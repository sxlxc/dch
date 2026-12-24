module

public import DCH.Merger.Machine.ReplaceBridgeStart
public import DCH.Merger.Machine.ReplaceCrossPlan

/-! Use the union of old and new rooms while retiring the cache. Every lookup outside the finite domain has a fixed default. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def contactDomain (I next : Inputs) : Set Point := {q | q∈I.points ∨ q∈next.points}

def contactRooms (I next : Inputs) (room : Point→Bool→ℕ) :=
  (fun q => room q true) '' contactDomain I next

def onContacts (I next : Inputs) (p : Point) (f : Point→ℕ) (q : Point) :=
  if q∈contactDomain I next then f q else f p

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas
local notation "src_" => fun g => SharedHandle.Creation.cells g A B
local notation "foot_" => footprint root l r A B es

variable {ent : BridgeEntry post prior v room}
local notation "domain_" => contactDomain I (J)
local notation "points_" => contactRooms I (J) room
local notation "loc_" => onContacts I (J) p post.loc
local notation "inc_" => onContacts I (J) p (fun x => room x true)
local notation "joint_" => IncidenceSpace post room points_ domain_ loc_ inc_
local notation "layout_" => RetirementLayout post prior room

theorem BridgeImage.coordinates (rep : before_) {q} : q∈(A++B).map Cell.point ↔ q∈I.points := by
  obtain ⟨_,tab⟩ := rep.ready
  simp [Inputs.points,←tab.left,←tab.right]

theorem source_point {I : Inputs} {d : Bool} {q} (m : q∈(I.side d).toFinset) : q∈I.points := by
  cases d
  · exact Finset.mem_union_left _ m
  · exact Finset.mem_union_right _ m

theorem BridgeEntry.contact_unique (ent : BridgeEntry post prior v room)
    (rep : before_) (layout : layout_) {x y : Point} (a : x∈domain_) (b : y∈domain_)
    {f g : Bool} (eq : room x f=room y g) : x=y ∧ f=g := by
  rcases a with a|a <;> rcases b with b|b
  · have m := rep.coordinates.mpr a
    have n := rep.coordinates.mpr b
    rw [ent.carried x m,ent.carried y n] at eq
    exact rep.unique _ m _ n _ _ eq
  · exact ent.room_match layout a b eq
  · obtain ⟨same,flags⟩ := ent.room_match layout b a eq.symm
    exact ⟨same.symm,flags.symm⟩
  · exact ent.unique x (post.coord_of_point a) y (post.coord_of_point b) _ _ eq

theorem BridgeEntry.incidence (ent : BridgeEntry post prior v room) (rep : before_)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) : joint_ := by
  obtain ⟨_,table⟩ := rep.ready
  have layout := ent.retirement_facts table legal gone atlas rep.arcs rep.private_ rep.unique
  have seen : p∈I.points := upperVertices_subset _ (mem_upperChain.mp legal.exposed)
  have old : p∈domain_ := Or.inl seen
  have excluded {j} (public_ : post.publicRow j) : j∉points_ := by
    rintro ⟨z,m,rfl⟩
    rcases m with m|m
    · exact ent.public_away_old table legal atlas rep.arcs rep.private_ layout public_ z m true rfl
    · exact ent.public_away layout public_ m true rfl
  have covered {q} (m : q∈domain_) : post.publicRow (post.loc q) := by
    rcases m with m|m
    · by_cases eq : q=p
      · rw [eq];exact post.old_handle legal.exposed
      · exact post.public_handle (retains_input m eq)
    · exact post.public_handle m
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ => excluded,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  · intro q m
    exact ite_eq_left (show q∈domain_ from Or.inr m)
  · intro q m
    have here : q∈domain_ := Or.inr m
    exact ⟨here,ite_eq_left here⟩
  · intro x m y n eq
    have hit : x∈domain_ := (Finset.mem_union.mp m).elim (fun h => .inl (source_point h)) (fun h => .inr (source_point h))
    simp only [onContacts,hit,n,↓reduceIte] at eq
    exact (ent.contact_unique rep layout hit n eq).1
  · intro q
    unfold onContacts
    split
    next m => exact ⟨q,m,rfl⟩
    next => exact ⟨p,old,rfl⟩
  · intro q
    unfold onContacts
    split
    next m => exact excluded (covered m)
    next => exact excluded (covered old)
  · rintro q ⟨z,m,eq⟩
    by_cases h : q∈domain_
    · exact Bool.noConfusion (ent.contact_unique rep layout m h eq).2
    have missing := ent.unused q (fun o => h (.inl (rep.coordinates.mp o)))
      (fun n => h (.inr (post.point_of_coord n))) false
    have hdr : post.publicRow l := .inl (active_cases.mpr (.inl (by simp)))
    exact excluded hdr ⟨z,m,eq.trans missing⟩

end DCH.Merger.Physical.PaperReplace
