module

public import DCH.Merger.Machine.ReplaceDroppedWindow

/-! Remove the released addresses from both sides of the finite
comparison's write specification. The two queue heads, membership
and all public references survive the same release walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {x : PreparedWindow (I:=I) (d:=d) (p:=p) (L:=L) patch s}
  {k : Mem} {dest : Tagged→ℕ} {h : Storage}
local notation "rows_" => x.w.before++x.middle++x.w.after_
local notation "keys_" => List.map (fun z => x.owner (ownerKey z)) (first::after_.records)
local notation "pass_" => Committed I (I.replace d p L) d s k x.P x.prev x.stamps x.pub lost born

def withoutSites (s u : Mem) (ids : List ℕ) : Mem := ⟨u.reg,eraseAll s.heap ids⟩

private theorem erased_comparison {h k P prev stamps rs ids side}
    (writes : CommitWrites h k P prev stamps rs side) :
    CommitWrites (eraseAll h ids) (eraseAll k ids) P prev stamps rs side := by
  refine ⟨?_,writes.outside,?_,?_⟩
  · intro i f a b c d
    by_cases hit : i∈ids
    · simp [FingerTree.Code.read,eraseAll_lookup,hit]
    · exact (drop_read _ _ hit).trans ((writes.frame _ _ a b c d).trans (drop_read _ _ hit).symm)
  · intro i ref
    have off : i∉ids := by
      intro m
      obtain ⟨p,rd⟩ := ref
      simp [FingerTree.Code.read,eraseAll_lookup,m] at rd
    exact (writes.refs _ (ref.copy (drop_read _ _ off).symm)).copy (drop_read _ _ off)
  · intro i mi g
    by_cases hit : i∈ids
    · simp [FingerTree.Code.read,eraseAll_lookup,hit]
    · exact (drop_read _ _ hit).trans ((writes.opposite _ mi g).trans (drop_read _ _ hit).symm)

private theorem erased_columns {h ids} {vs : List Row}
    (off : ∀i∈ids,i∉addresses vs) (st : CertificateDifference.Stream h vs) :
    CertificateDifference.Stream (eraseAll h ids) vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    have same (f) := drop_read h f (ids:=ids) (j:=v.1) (fun m => off _ m List.mem_cons_self)
    obtain ⟨⟨b,pos,num,den⟩,next,tail⟩ := st
    exact ⟨⟨b,pos,(same 0).trans num,(same 7).trans den⟩,(same 1).trans next,
      ih (fun i m hit => off _ m (.tail _ hit)) tail⟩

theorem Droppable.committed (safe : Droppable x post room dir addr) (pass : pass_)
    (rows : ent.Boundaries s dir addr x.pub) {u : Mem} (heap : u.heap=eraseAll k.heap x.dead)
    (ports : ∀j : Reg,j≠52 → j≠87 → u.reg j=k.reg j) :
    Committed I (J) d (withoutSites s u x.dead) u x.P x.prev x.stamps x.pub lost born := by
  have off (i) (mi : i∈x.dead) : i∉addresses lost ∧ i∉addresses born := by
    have m := safe.queue pass rows mi
    simpa only [CertificateDifference.addresses,List.map_append,List.mem_append,not_or] using m
  have delta := pass.delta
  refine ⟨⟨(ports _ (by decide) (by decide)).trans delta.lostHead,?_,
    (ports _ (by decide) (by decide)).trans delta.newHead,?_,
    delta.lostLabels,delta.freshLabels,delta.lostOnce,delta.freshOnce⟩,?_,pass.named,?_,?_,fun _ _ => rfl⟩
  · rw [heap]
    exact delta.lostLinks.copy (fun i m => drop_read _ _ (fun hit => (off i hit).1 m))
  · rw [heap]
    exact delta.newLinks.copy (fun i m => drop_read _ _ (fun hit => (off i hit).2 m))
  · rw [heap];exact erased_columns (fun i m => (off i m).2) pass.stream
  · simp only [withoutSites,heap,eraseAll_keys,pass.keys]
  · rw [heap];exact erased_comparison pass.writes

theorem Droppable.boundaries (safe : Droppable x post room dir addr) (pass : pass_)
    (rows : ent.Boundaries s dir addr x.pub) {u : Mem}
    (ports : ∀j : Reg,j≠52 → j≠87 → u.reg j=k.reg j) :
    ent.Boundaries (withoutSites s u x.dead) dir addr x.pub := by
  have dirOff : dir∉x.dead := fun m => (safe.old _ m).2.2.1 rfl
  refine ⟨⟨fun j m f => (drop_read _ _ (fun hit => (safe.old j hit).1 m)).trans (rows.frame.public_ j m f),
    fun q g f m => (drop_read _ _ (fun hit => (safe.old _ hit).2.1 q g rfl)).trans (rows.frame.slots q g f m),
    fun z mz f m => (drop_read _ _ (fun hit => (safe.old _ hit).2.2.2.1 z mz rfl)).trans (rows.frame.event z mz f m),
    fun i => (drop_read _ _ dirOff).trans (rows.frame.directory i),?_⟩,
    fun i => (drop_read _ _ dirOff).trans (rows.fingers i),rows.located,?_⟩
  · intro i mi
    have ok : i≠52 ∧ i≠87 ∧ i∉[20,42] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mi
      rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (ports _ ok.1 ok.2.1).trans ((pass.ports _ ok.2.2).trans (rows.frame.ports _ mi))
  · intro z mz
    obtain ⟨fresh,⟨q,id,meet,pair,a,b,c,d⟩⟩ := rows.born z mz
    have off : (x.pub z.point).addr∉x.dead := fun m => (safe.old _ m).2.2.2.2 z mz rfl
    exact ⟨fresh,⟨q,id,meet,pair,(drop_read _ _ off).trans a,(drop_read _ _ off).trans b,
      (drop_read _ _ off).trans c,(drop_read _ _ off).trans d⟩⟩

theorem Droppable.release (safe : Droppable x post room dir addr) (pass : pass_)
    (rows : ent.Boundaries s dir addr x.pub) (current : x.current k.heap) :
    let m := patch.old.localPart.live.records.length
    ∃u : Mem,dropSites.Runs k u (4*m+1) k.size ∧ u.size+m=s.size ∧ x.current u.heap ∧
      Committed I (J) d (withoutSites s u x.dead) u x.P x.prev x.stamps x.pub lost born ∧
      ent.Boundaries (withoutSites s u x.dead) dir addr x.pub := by
  obtain ⟨old_,links,end_⟩ := safe.links pass rows
  have start : k.reg 52=nextAt x.dead (rowHead x.w.after_) := by
    rw [pass.ports _ (by decide),x.cur,PreparedWindow.dead]
    cases x.w.middle <;> rfl
  obtain ⟨u,run,heap,count,regs⟩ := drop_sites k x.dead _ x.old_nodup links end_ start
    ((pass.ports _ (by decide)).trans x.end_)
  have size : k.size=s.size := congrArg Finset.card pass.keys
  have length : x.dead.length=patch.old.localPart.live.records.length := by
    rw [PreparedWindow.dead,List.length_map,x.w.changed.length_eq]
  rw [length] at run count
  refine ⟨u,run,count.trans size,?_,safe.committed pass rows heap regs,safe.boundaries pass rows regs⟩
  rw [heap]
  exact MarkedSites.erase current old_ x.private_ (fun m => (x.old_away m).1 rfl)
    (fun _ m => safe.retained m) safe.owners safe.sources

end DCH.Merger.Physical.PaperReplace
