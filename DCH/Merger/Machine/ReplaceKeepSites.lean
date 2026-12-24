module

public import DCH.Merger.Machine.ReplaceKeepArchive

/-! Recover the certificate directory, site stream, shell links, marker data and incidences using only their live addresses. -/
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

theorem stream (s : EqualityIndex.Stream h rows) (kept : ∀z∈rows,Keeps h k z.addr)
    (ends : ∀z∈rows,∀a b,z.ends=some (a,b) → Keeps h k a.addr ∧ Keeps h k b.addr) :
    EqualityIndex.Stream k rows := by
  induction rows with
  | nil => trivial
  | cons z zs ih =>
    have row := kept z List.mem_cons_self
    refine ⟨⟨(row.word 1).trans s.1.1,(row.word 0).trans s.1.2.1,?_⟩,
      ih s.2 (fun _ m => kept _ (.tail _ m)) (fun _ m => ends _ (.tail _ m))⟩
    intro a b eq
    obtain ⟨u,v⟩ := ends z List.mem_cons_self a b eq
    obtain ⟨link,left,right⟩ := s.1.2.2 a b eq
    exact ⟨(row.word 2).trans link,u.endRow left,v.endRow right⟩

theorem Public.routing (keep : retain) (rep : represented) {z} (m : z∈cells d A B) :
    Routing k (locate es) (fun q => room q true) z := by
  have bound := in_body m
  have point := body_point rep m
  have st := rep.route bound
  obtain ⟨c,b⟩ := keep.src.body z bound
  exact ⟨⟨(c.word 0).trans st.payload.1,payload b st.payload.2⟩,
    (c.word 2).trans st.backlink,((keep.src.name rep _ point).word 7).trans st.target,
    (keep.slot _ point true).live st.live⟩

theorem Private.marks (hold : privateRows) (reg : registry h) (kept : retain)
    (hit : Recorded I whole) (prior : marked h) :
    Marks k rooms (publicEvent owners) (whole.records.map ownerKey) rows := by
  refine transportPairs prior.marks ?_
  intro key m z mz mark
  have cell (q) (seen : q∈crossingOf key) : Keeps h k (publicEvent owners q).addr := by
    have mem := hit.marker m seen
    change Keeps h k (owners (finiteTag q).point).publicId
    rw [reg.located _ mem]
    exact kept.event _ (Finset.mem_filter.mp mem).1
  exact ⟨mark.sitePrivate,((hold.site _ mz).word 4).trans mark.publicId,
    fun q hv => ⟨(mark.crossing q hv).1,(cell q hv).column (mark.crossing q hv).2⟩,
    fun q hv => (mark.next q hv).copy ((cell q hv).word _)⟩

theorem Private.marked_sites (hold : privateRows) (reg : registry h) (kept : retain)
    (rep : represented) (hit : Recorded I whole) (prior : marked h) : marked k := by
  have r := prior.resident
  have dir_ := r.directory
  refine ⟨⟨r.image,⟨?_,(hold.header.word 1).trans dir_.initial,stream dir_.links hold.site ?_⟩,
    r.unique,?_,?_⟩,(hold.header.word 0).trans prior.header,hold.marks reg kept hit prior⟩
  · refine transportPairs dir_.names ?_
    intro i m _ _ link
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact ((hold.guard _ (hit.register mv) d).word 8).trans link
  · intro z m a b eq
    obtain ⟨⟨q,mq,rfl⟩,⟨w,mw,rfl⟩⟩ := hit.endpoints r.image m eq
    exact ⟨hold.face _ mq,hold.face _ mw⟩
  · intro z m
    refine ⟨(r.data _ m).1,?_⟩
    intro a b eq e me pair mp
    obtain ⟨⟨q,mq,rfl⟩,⟨w,mw,rfl⟩⟩ := hit.endpoints r.image m eq
    have input : pair.1∈cells d A B ∧ pair.2∈cells d A B := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at me
      rcases me with rfl|rfl
      · exact reg.shells _ mq _ mp
      exact reg.shells _ mw _ mp
    exact ⟨kept.routing rep input.1,kept.routing rep input.2⟩
  · intro q m g
    have eq := (kept.slot q m true).word (EqualityIndex.field d g)
    exact ⟨fun j v => eq.trans ((r.incidence _ m g).1 j v),fun v => eq.trans ((r.incidence _ m g).2 v)⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
