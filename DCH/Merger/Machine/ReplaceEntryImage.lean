module

public import DCH.Merger.Machine.ReplaceEntryCache

/-! Derive the addresses needed by the marked rows from finite crossing geometry and the actual site list. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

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

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}
local notation "orig_" => guardOf d selected owners
local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "registry_" => FaceRegistry post v room dir addr faces G
local notation "marked_" => MarkedSites v.heap faces (publicEvent owners) orig_ whole start priorRows points_ domain_ loc_ inc_ d
local notation "held_" => ArchiveRows was I d root l r A B es prior dir addr G start priorRows selected owners faces
local notation "tag_" => fun g : EdgeEquality S V G => faces (EdgeEquality.point g)
local notation "log_" => logOf tag_ whole
local notation "prevD" => SetLike.coe (Inputs.points I)
local notation "prevP" => (fun q => prior q true) '' prevD
local notation "prior_" => MarkedSites was faces (publicEvent owners) orig_ whole start priorRows
  prevP prevD (locate es) (fun q => prior q true) d

def Recorded {U W : Finset Point} {G : Finset Shortcut} {t : CandidateTable U} {x y : SiteEnd U W G}
    (I : Inputs) (w : Sites t x y) :=
  ∀e : EdgeEquality U W G,SiteEnd.equality e∈x::w.records → finiteTag e.point∈finiteTags I

theorem recorded (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V))
    (dom : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x) :
    Recorded I whole := by
  intro e m
  have range : e.point.1∈Set.Icc a.point.1 b.point.1 := by
    rcases List.mem_cons.mp m with h|hr
    · subst a;exact ⟨le_rfl,whole.order⟩
    · have h := whole.record_range _ hr
      exact ⟨h.1.le,h.2⟩
  obtain ⟨one,two⟩ := dom _ range
  refine Finset.mem_filter.mpr ⟨(finite_member ok gp ex d (z:=finiteTag e.point) rfl).mpr ?_,rfl⟩
  exact ⟨((upperHull_iff_graph_or_ray e.point).mp e.front).resolve_right (fun ray => ray.2.1 one),
    ((upperHull_iff_graph_or_ray e.point).mp ((front_unchanged cuts e.inner).mp e.facing)).resolve_right
      (fun ray => ray.2.1 two)⟩

theorem Recorded.register (hit : Recorded I whole) {z} (m : z∈a::whole.records) :
    registered I d (ownerKey z) := by
  cases z with
  | equality e => exact hit e m
  | selected c => exact upperVertices_subset _ c.rays.vertex

theorem Recorded.marker (hit : Recorded I whole) {key} (m : key∈whole.records.map ownerKey)
    {q} (lookup : q∈crossingOf key) : finiteTag q∈finiteTags I := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  cases z with
  | selected => simp [ownerKey,crossingOf] at lookup
  | equality e =>
    obtain rfl : e.point=q := by simpa [ownerKey,crossingOf] using lookup
    exact hit e (.tail _ mz)

theorem Recorded.endpoints (hit : Recorded I whole) (img : SiteImage tag_ whole priorRows)
    {z} (m : z∈priorRows) {u w} (e : z.ends=some (u,w)) :
    (∃q,finiteTag q∈finiteTags I ∧ u=faces q) ∧ (∃q,finiteTag q∈finiteTags I ∧ w=faces q) := by
  induction img with
  | nil => cases m
  | forward v empty _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [empty] at e;cases e
    exact ih (fun x mx => hit x (.tail _ mx)) m
  | @reverse l r _ _ _ v ends _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (ends.symm.trans e))
      exact ⟨⟨l.point,hit l List.mem_cons_self,rfl⟩,⟨r.point,hit r (.tail _ List.mem_cons_self),rfl⟩⟩
    exact ih (fun x mx => hit x (.tail _ mx)) m

theorem transportPairs {α β : Type*} {p q : α → β → Prop} {us : List α} {vs : List β}
    (links : List.Forall₂ p us vs) (step : ∀u∈us,∀v∈vs,p u v → q u v) : List.Forall₂ q us vs := by
  induction links with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons (step _ List.mem_cons_self _ List.mem_cons_self a)
      (ih (fun u m v n => step u (.tail _ m) v (.tail _ n)))

theorem keepStream {h k : Storage} {xs : List SiteRow}
    (stream : EqualityIndex.Stream h xs) (same : ∀z∈xs,∀f,read k z.addr f=read h z.addr f)
    (ends : ∀z∈xs,∀u w,z.ends=some (u,w) → u.Stored k ∧ w.Stored k) : EqualityIndex.Stream k xs := by
  induction xs with
  | nil => trivial
  | cons z xs ih =>
    have keep := same z List.mem_cons_self
    have prev := stream.1
    exact ⟨⟨(keep 1).trans prev.1,(keep 0).trans prev.2.1,
      fun u w eq => ⟨(keep 2).trans (prev.2.2 u w eq).1,ends z List.mem_cons_self u w eq⟩⟩,
      ih stream.2 (fun z m => same z (.tail _ m)) (fun z m => ends z (.tail _ m))⟩

end DCH.Merger.Physical.PaperReplace
