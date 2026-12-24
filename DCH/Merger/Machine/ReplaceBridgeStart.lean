module

public import DCH.Merger.Machine.ReplaceMarkedCall
public import DCH.Merger.Machine.PaperSplicePublic

/-! Enter through the public locator and packet. Keep the source boundary at which the read-only guard lookup can run, then allocate the bridge rooms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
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

def sourceEntry (d : Bool) : Routine R F := .seq 5 (spliceEntry d) prepareBridges

def sourceState (h : Storage) (d : Bool) : (sourceEntry d).machine.State :=
  ⟨(sourceEntry d).first,fun _ => .nil,h⟩

def marshalling (h : Storage) (d : Bool) (L : List Point) (reuse : Point→Option ℕ) :=
  ((interface (sourceEntry d)).marshalUsing (sourceState h d) reuse L).bases

def openTime (d : Bool) (n : ℕ) := entryTime d n+1+(Capture.purge.cost+22*n+8)
def openPeak (h : Storage) (n : ℕ) := h.keys.card+5*n+4
def openScale := entryTime false 0+entryTime true 0+Capture.purge.cost+60

theorem open_time (d : Bool) (n : ℕ) : openTime d n≤openScale*(1+n) := by
  unfold openTime openScale entryTime sourceTime
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_right n (show 51≤entryTime false 0+entryTime true 0+Capture.purge.cost+60 from by omega)
  unfold entryTime sourceTime at this
  cases d <;> omega

/-- The source call stops at t. The guard queries read t without changing its heap.
Room allocation starts from the saved registers in t. -/
structure SourceRun (was : Storage) (d : Bool) (handle : ℕ) (L : List Point)
    (reuse : Point→Option ℕ) (t v : Mem) : Prop where
  splice : (spliceEntry d).Runs (entryStore (sourceEntry d) (sourceState was d) handle L reuse) t
    (entryTime d L.length) (was.keys.card+3*L.length+4)
  rooms : prepareBridges.Runs t v (Capture.purge.cost+22*L.length+8) (t.size+2*L.length)
  held : t.size≤was.keys.card+3*L.length+4
  size : v.size≤openPeak was L.length

theorem SourceRun.execute {handle reuse} (call : SourceRun was d handle L reuse t v) :
    (sourceEntry d).Runs (entryStore (sourceEntry d) (sourceState was d) handle L reuse)
      v (openTime d L.length) (openPeak was L.length) :=
  (Routine.seq_runs 5 call.splice call.rooms).mono le_rfl (by have := call.held;unfold openPeak;omega)

/-- The caller may reuse an input base. Every other address in the
marshalled list is separate from all pre-existing private rows. -/
def InputBases (was : Storage) (occupied : List ℕ) (xs : List Cell) :=
  ∀c∈xs,c.base∈was.keys → c.base∈occupied

theorem InputBases.outside (keep : InputBases was foot_ xs) {j} (live : j∈was.keys) (off : j∉foot_) :
    ∀c∈xs,c.base≠j := fun c m eq => off (eq ▸ keep c m (eq ▸ live))

theorem BridgeImage.entry (rep : before_) : EntryImage was I (locate es) src_ := by
  obtain ⟨regs,table⟩ := rep.ready
  exact ⟨sources_of_ready table,rep.shown,rep.incoming,root,l,r,es,regs,table,fun _ _ => rfl⟩

theorem BridgeImage.bases (rep : before_) {reuse : Point→Option ℕ}
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (values : xs.map Cell.point=L)
    (pairs : xs.map (fun z => (z.point,z.base))=marshalling was d L reuse) :
    InputBases was foot_ xs := by
  obtain ⟨regs,table⟩ := rep.ready
  intro q h live
  have row : (q.point,q.base)∈marshalling was d L reuse :=
    pairs ▸ List.mem_map_of_mem (f:=fun z : Cell => (z.point,z.base)) h
  have used := Native.reused (interface (sourceEntry d)) (sourceState was d) reuse L row live
  obtain ⟨g,mem,bid⟩ := policy q.point (values ▸ List.mem_map_of_mem (f:=Cell.point) h) q.base used
  obtain ⟨z,mz,pt⟩ := table.find mem
  have id : z.base=q.base := (table.base_id mz).symm.trans (pt ▸ bid)
  rw [←id]
  have member := List.mem_map_of_mem (f:=Cell.base) (Retained.side_in (d:=g) mz)
  simp only [footprint,List.mem_cons,List.mem_append]
  exact .inr (.inr (.inr (.inl (.inr member))))

theorem BridgeImage.public_bases (rep : before_) (keep : InputBases was foot_ xs)
    (gp : GeneralPosition I.points) (ex : exclusive I) : PublicBases I xs dir addr := by
  obtain ⟨_,table⟩ := rep.ready
  intro c m
  exact ⟨keep.outside (Retained.read_live (rep.events.rays.cache (false,false))) rep.events.rays.reserved _ m,
    fun z mz => let data := rep.events.allocated table.legal gp ex z mz
                keep.outside data.1 data.2.2.1 _ m⟩

theorem BridgeImage.enter (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i)
    (eqs : EqualityFields was prior slots src_) :
    ∃t v xs room,SourceRun was d (locate es p) L reuse t v ∧
      xs.map (fun z : Cell => (z.point,z.base))=marshalling was d L reuse ∧
      InputBases was foot_ xs ∧
      ∃post : SplicePost was t I d p L root l r A B es xs slots,
        Nonempty (BridgeEntry post prior v room) ∧ CutMarks was v.heap A B p (atlas.data p) prior room ∧
        v.size≤was.keys.card+5*L.length+(bankIds post.bank).length := by
  obtain ⟨regs,table⟩ := rep.ready
  obtain ⟨xs,packet,size,shown,arcs,_⟩ := public_packet_at (sourceEntry d) d (sourceState was d) I p L A B
    (locate es) rep.entry table (fun _ _ => rfl) legal reuse policy atlas prior rep.arcs
  obtain ⟨t,run,post,limit⟩ := splice_runs packet legal gone ex ex' shown atlas prior arcs slots eqs
  obtain ⟨v,room,rooms,⟨ent⟩,marks⟩ := post.prepare_bridges table atlas rep.arcs rep.private_ rep.unique
  have key : (sourceState was d).heap.keys.card=was.keys.card := rfl
  rw [key] at size
  have bound := post.bypasses.2.1
  have count := ent.size
  exact ⟨t,v,xs,room,⟨run.mono le_rfl (by omega),rooms,by omega,by unfold openPeak;omega⟩,
    packet.bases,rep.bases policy packet.points packet.bases,post,⟨ent⟩,marks,by omega⟩

end DCH.Merger.Physical.PaperReplace
