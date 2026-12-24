module

public import DCH.Merger.Machine.ReplaceRetireSafe

/-! Uniqueness of the concrete addresses in two logical descriptions of the same returned heap. Site rows follow the links at the saved header. Ray addresses are determined by the four directory fields. -/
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


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Reclaim
variable {h k : Storage} {dead : List ℕ} {i j : ℕ}
  {root l r dir : ℕ} {A B : List Cell} {es : List Item} {room : Point→Bool→ℕ}
  {addr : Tagged→ℕ} {old : Ray→Option RayRow} {atlas : Atlas I (fun g => cells g A B)}
  {reg : Fin 10→Word}
local notation "sourceRows" => footprint root l r A B es
local notation "represented" => BridgeImage h I root l r A B es room dir addr old atlas
local notation "saved" id:max => ArchiveRow h I (footprint root l r A B es) room dir addr id

local notation "oldTable" => SharedHandle.Creation.Ready (Memory.mk reg h) I root l r A B es
local notation "newTable" => SharedHandle.Creation.Ready (Memory.mk reg k) I root l r A B es
variable {slots : Bool→Point→Bool→Option ℕ}

local notation "retain" => Public h k I root l r A B es room dir addr

variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset}
  {a b : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G} {whole : Sites table a b}
  {selected : Point→ℕ} {start : ℕ} {rows : List SiteRow} {owners : Point→OwnerPair} {faces : Point→EndRow}

local notation "registry" mem:max => ArchiveRows mem I d root l r A B es room dir addr G start rows selected owners faces
local notation "rooms" => (fun q => room q true) '' (SetLike.coe (Inputs.points I))
local notation "guide" => guardOf d selected owners
local notation "marked" mem:max => MarkedSites mem faces (publicEvent owners) guide whole start rows rooms I.points
  (locate es) (fun q => room q true) d

local notation "privateRows" => Private h k I d start rows selected owners faces

variable {es₂ : List Item} {dst : Tagged→ℕ} {rays₂ : Ray→Option RayRow}
  {atlas₂ : Atlas I (fun g => cells g A B)}
local notation "secondTable" => BridgeImage h I root l r A B es₂ room dir dst rays₂ atlas₂

theorem addresses_eq {us vs : List SiteRow} (one : EqualityIndex.Stream h us)
    (two : EqualityIndex.Stream h vs) (same : rowHead us=rowHead vs) :
    us.map SiteRow.addr=vs.map SiteRow.addr := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all [rowHead,name]
  | cons u us ih =>
    cases vs with
    | nil => simp [rowHead,name] at same
    | cons v vs =>
      have id : u.addr=v.addr := by simpa [rowHead,name] using same
      have next := one.1.1
      rw [id] at next
      exact congrArg₂ List.cons id (ih one.2 two.2 (Option.some.inj (next.symm.trans two.1.1)))

theorem footprint_sub (rep : represented) (new : secondTable)
    (names : ∀q∈I.points,locate es q=locate es₂ q)
    (mem : i∈footprint root l r A B es₂) : i∈sourceRows := by
  have ref : ∀i∈es₂.map Item.addr,i∈es.map Item.addr := by
    intro j m
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,tab⟩ := new.ready
    obtain ⟨_,oldTab⟩ := rep.ready
    have body := List.mem_map_of_mem (f:=Cell.point) (tab.primary_in he)
    obtain ⟨x,mx,_,id⟩ := oldTab.item body
    exact List.mem_map.mpr ⟨x,mx,id.trans ((names _ (new.coordinates.mp body)).trans (locate_mem tab.points he))⟩
  simp only [footprint,List.mem_cons,List.mem_append] at mem ⊢
  exact mem.imp_right fun m => m.imp_right fun m => m.imp_right fun m => m.imp_right (ref i)

theorem event_same (rep : represented) (new : secondTable)
    (finite : ∀z∈finiteTags I,addr z=dst z)
    (gp : GeneralPosition I.points) (ex : exclusive I) {z} (m : z∈I.eventSet) : addr z=dst z := by
  by_cases tag : z.tag=.finite
  · exact finite _ (Finset.mem_filter.mpr ⟨m,tag⟩)
  obtain ⟨_,tab⟩ := rep.ready
  have s := rep.events.rays
  have t := new.events.rays
  obtain ⟨g,e,me,rfl⟩ := ray_present tab.legal gp ex s.correct m tag
  have one : old g=some e := me
  have equal := (s.correct g).trans (t.correct g).symm
  have eq := Option.some.inj ((s.table g).symm.trans (t.table g))
  cases other : rays₂ g with
  | none => simp [one,other] at equal
  | some a =>
    have id : directed g.2 e=directed g.2 a := by simpa only [one,other,Option.map_some,Option.some.injEq] using equal
    have keys : e.addr=a.addr := by simpa [rowWord,one,other] using eq
    rw [←s.names _ _ me,id,←t.names g a other,keys]

theorem move_row (rep : represented) (new : secondTable)
    (names : ∀q∈I.points,locate es q=locate es₂ q)
    (finite : ∀z∈finiteTags I,addr z=dst z)
    (gp : GeneralPosition I.points) (ex : exclusive I) (ok : saved i) :
    ArchiveRow h I (footprint root l r A B es₂) room dir dst i :=
  ⟨ok.live,fun m => ok.reserved (footprint_sub rep new names m),ok.apart,ok.dirOff,
    fun _ m => by rw [←event_same rep new finite gp ex m];exact ok.events _ m⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
