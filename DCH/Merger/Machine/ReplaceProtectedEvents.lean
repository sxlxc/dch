module

public import DCH.Merger.Machine.ReplaceEventArchive

/-! Old event ownership through the source splice and allocation of new
rooms. Only the packet bases can be supplied externally. The caller
never hands out a private event record as a point base. -/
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

variable {s u : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room}
local notation "ctx_" => ent.scheduledContext old lost
local notation "events_" => EventArchive was I root dir (fun g => cells g A B) (locate es) prior addr old (footprint root l r A B es)

def PublicBases (I : Inputs) (xs : List Cell) (dir : ℕ) (addr : Tagged→ℕ) :=
  ∀c∈xs,c.base≠dir ∧ ∀z∈I.eventSet,c.base≠addr z

structure BridgeEntry.ProtectedEvents (ent : BridgeEntry post prior v room)
    (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  master : read v.heap root 0=some (.ptr dir)
  directory : dir∈v.heap.keys ∧ ¬post.publicRow dir ∧ (∀q g,room q g≠dir) ∧ ∀f,read v.heap dir f=read was dir f
  event : ∀z∈I.eventSet,addr z∈v.heap.keys ∧ addr z≠dir ∧ ¬post.publicRow (addr z) ∧
    (∀q g,room q g≠addr z) ∧ ∀f,read v.heap (addr z) f=read was (addr z) f

theorem BridgeEntry.protected_events (ent : BridgeEntry post prior v room) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (events : events_) (packet : PublicBases I xs dir addr) : ent.ProtectedEvents dir addr := by
  have dirLive := Retained.read_live (events.rays.cache (false,false))
  obtain ⟨alive,off,get⟩ := ent.old_private table dirLive events.rays.reserved events.rays.private_
  refine ⟨?_,⟨alive,post.old_public_away table legal dirLive events.rays.reserved (fun _ m => (packet _ m).1),off,get⟩,?_⟩
  · have pub : root∈activeRows root l r (post.chain false) (post.chain true) post.loc :=
      active_cases.mpr (.inl List.mem_cons_self)
    exact (ent.active _ pub 0 (by decide)).trans (post.master _ events.rays.master)
  · intro z m
    obtain ⟨live,ne,private_,apart⟩ := events.allocated table.legal gp ex z m
    obtain ⟨retained,slot,same⟩ := ent.old_private table live private_ apart
    exact ⟨retained,ne,post.old_public_away table legal live private_ (fun c mc => (packet c mc).2 z m),slot,same⟩

/-- Field equality across the certificate update. The update may write
the lost-equality and shortcut slots of the second room and may rethread
the old equality rows in the two temporary lists. -/
structure BridgeEntry.CertificateFrame (ent : BridgeEntry post prior v room) (s : Mem)
    (dir : ℕ) (addr : Tagged→ℕ) : Prop where
  public_ : ∀i,post.publicRow i → ∀f,read s.heap i f=read v.heap i f
  slots : ∀q g,∀f : Fin 9,f.val<4 ∨ g=false ∧ f∈[5,6] → read s.heap (room q g) f=read v.heap (room q g) f
  event : ∀z∈I.eventSet,∀f : Fin 9,f∈[0,2,3,7] ∨ z.tag≠.finite ∧ f=1 → read s.heap (addr z) f=read v.heap (addr z) f
  directory : ∀i,read s.heap dir (addressField i)=read v.heap dir (addressField i)
  ports : ∀i : Reg,i∈[0,1,2,3,5,16,17,19,24,25,26,27,49] → s.reg i=t.reg i

theorem live_at_zero {h k : Storage} {i} (live : i∈h.keys) (eq : read k i 0=read h i 0) : i∈k.keys := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  exact Retained.read_live (eq.trans (show read h i 0=some (row 0) by simp [FingerTree.Code.read,lk]))

theorem BridgeEntry.CertificateFrame.rows (fr : ent.CertificateFrame s dir addr) (protected_ : ent.ProtectedEvents dir addr)
    (new_ : ∀r∈born,r.1∉v.heap.keys) : ent.EventRows s dir addr born := by
  have fresh_ (i) (m : i∈v.heap.keys) : i∉addresses born := by
    intro hit
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp hit
    exact new_ b mb (eq ▸ m)
  refine ⟨?_,?_,fun x g => ⟨live_at_zero (ent.allRooms x g) (fr.slots _ _ 0 (.inl (by decide))),protected_.directory.2.2.1 x g⟩⟩
  · intro j m
    have live := ent.public_live m
    exact ⟨live_at_zero live (fr.public_ j m 0),fun eq => protected_.directory.2.1 (eq ▸ m),
      fresh_ _ live,fun z mz eq => (protected_.event z mz).2.2.1 (eq ▸ m)⟩
  · intro z mz
    obtain ⟨live,_,_,off,_⟩ := protected_.event z mz
    exact ⟨live_at_zero live (fr.event z mz 0 (.inl (by decide))),fresh_ _ live,off⟩

theorem BridgeEntry.CertificateFrame.search (fr : ent.CertificateFrame s dir addr)
    {regs} (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es) : ent.SearchFrame s := by
  refine ⟨fun g j m f _ => fr.public_ _ (post.public_source (g:=g) m) f,
    fun g b j m f _ => fr.public_ _ (post.public_bypass m) f,
    fun q mq j f m => fr.public_ _ (ent.public_payload table private_ mq m) f,?_,?_⟩
  · intro q mq
    have handle : post.publicRow (post.loc q) := by
      rcases mq with m|⟨g,c,m,rfl⟩
      · exact post.old_handle m
      · exact .inl (active_cases.mpr (.inr (.inr (.inr
          (List.mem_map_of_mem (List.mem_map_of_mem (f:=Cell.point) (post.current_cell m)))))))
    exact ⟨fr.public_ _ handle _,fr.slots q true 3 (.inl (by decide)),fun g => fr.slots q g 2 (.inl (by decide)),
      fun g m => live_at_zero m (fr.slots q g 0 (.inl (by decide)))⟩
  · intro i mi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
    rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (fr.ports _ (by decide)).trans (ent.ports _ (by decide)).symm

theorem BridgeEntry.CertificateFrame.finite_reads (fr : ent.CertificateFrame s dir addr) (j f)
    (rd : ent.FiniteRead addr j f) : read s.heap j f=read v.heap j f := by
  cases rd with
  | event z f m _ k => exact fr.event z m f (.inl k)
  | pivot => exact fr.public_ _ (.inr (.inl (by simp [SplicePost.pivotRows]))) _
  | shell g => exact fr.public_ _ (.inr (.inl (by simp [SplicePost.pivotRows]))) _
  | face q g => exact fr.slots _ _ 1 (.inl (by decide))
  | slot q g => exact fr.slots _ _ _ (.inr ⟨rfl,by cases g <;> decide⟩)

end DCH.Merger.Physical.PaperReplace
