module

public import DCH.Merger.Machine.ReplaceFromDelta
public import DCH.Merger.Machine.ReplaceFiniteInput
public import DCH.Merger.Machine.ReplaceRayFingers

/-! Permanent event records owned by a merger, independent of the
temporary search queue. The master holds the ray directory pointer. A
finite event has two endpoint slots, and a ray has a directed table slot. -/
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

structure RayArchive (h : Storage) (I : Inputs) (root dir : ℕ) (src : Bool→List Cell)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (addr : Tagged→ℕ) (old : Ray→Option RayRow) (sourceRows : List ℕ) : Prop where
  master : read h root 0=some (.ptr dir)
  cache : RayScan.Directory h dir src
  table : RayScan.Table h dir old
  stamps : Stamped h old
  correct : Correct I old
  names : ∀i,∀e∈old i,e.addr=addr (directed i.2 e)
  partners : ∀i,∀e∈old i,NativePartners.Linked h loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e)
  reserved : dir∉sourceRows
  private_ : ∀q∈I.points,∀f,room q f≠dir
  privateSources : ∀i,∀e∈old i,e.addr∉sourceRows
  privateRooms : ∀i,∀e∈old i,∀q∈I.points,∀f,room q f≠e.addr

structure EventArchive (h : Storage) (I : Inputs) (root dir : ℕ) (src : Bool→List Cell)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (addr : Tagged→ℕ) (old : Ray→Option RayRow) (sourceRows : List ℕ) : Prop where
  finite : PaperReplace.FiniteArchive h I loc room addr sourceRows
  rays : RayArchive h I root dir src loc room addr old sourceRows

theorem EventArchive.allocated {h I root dir src loc room addr old sourceRows}
    (events : EventArchive h I root dir src loc room addr old sourceRows)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (z) (mz : z∈I.eventSet) :
    addr z∈h.keys ∧ addr z≠dir ∧ addr z∉sourceRows ∧ ∀q∈I.points,∀f,room q f≠addr z := by
  by_cases finite : z.tag=.finite
  · have col := events.finite.column z mz finite
    exact ⟨Retained.read_live col.choose_spec.2.1,Column.ne_directory col events.rays.cache,
      events.finite.privateSources z mz finite,events.finite.privateRooms z mz finite⟩
  · obtain ⟨i,e,me,rfl⟩ := ray_present ok gp ex events.rays.correct mz finite
    rw [←events.rays.names i e me]
    have st := events.rays.stamps i e me
    exact ⟨Retained.read_live st.choose_spec.2.1,row_ne_dir events.rays.cache st,
      events.rays.privateSources i e me,events.rays.privateRooms i e me⟩

theorem SplicePost.old_public_away (post : SplicePost was t I d p L root l r A B es xs slots) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L) {k} (live : k∈was.keys) (off : k∉footprint root l r A B es)
    (packet : ∀c∈xs,c.base≠k) : ¬post.publicRow k := by
  have handle (x) (m : x∈(A++B).map Cell.point) : post.loc x≠k := by
    obtain ⟨e,me,_,id⟩ := table.item m
    rw [(post.allHandles x m).1,←id]
    intro eq;apply off;rw [←eq];simp [footprint,List.mem_map_of_mem (f:=Item.addr) me]
  have shell (c) (m : c∈A++B) : c.addr≠k := by
    intro eq;apply off;rw [←eq];simp only [footprint,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem m)))))
  have base (c) (m : c∈A++B) : c.base≠k := by
    intro eq;apply off;rw [←eq];simp only [footprint,List.mem_cons,List.mem_append]
    exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem m)))))
  have split {c} (m : c∈post.chain false++post.chain true) : c∈A++B ∨ c∈xs :=
    (List.mem_append.mp m).elim (fun h => post.old_or_packet h) (fun h => post.old_or_packet h)
  rintro (m|m|m)
  · rcases active_cases.mp m with hd|sh|ba|pub
    · apply off;simp only [footprint,List.mem_cons,List.not_mem_nil,or_false] at *;tauto
    · obtain ⟨c,mc,eq⟩ := List.mem_map.mp sh
      rcases split mc with old|new_
      · exact shell c old eq
      · exact post.packetFresh c new_ (eq ▸ live)
    · obtain ⟨c,mc,eq⟩ := List.mem_map.mp ba
      exact (split mc).elim (fun h => base c h eq) (fun h => packet c h eq)
    · obtain ⟨x,mx,eq⟩ := List.mem_map.mp pub
      obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mx
      rcases split mc with old|new_
      · exact handle _ (List.mem_map_of_mem old) eq
      · exact (post.freshHandles c new_).1 (eq ▸ live)
  · have prev := Retained.side_in (d:=d) (A:=A) (B:=B)
      (show post.guards.old∈cells d A B from
        (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self))
    simp only [SplicePost.pivotRows,List.mem_cons,List.not_mem_nil,or_false] at m
    exact m.elim (Ne.symm (shell _ prev)) (fun h => h.elim (Ne.symm (base _ prev))
      (Ne.symm (handle p (ready_visible_coord table legal.exposed))))
  · exact post.bypasses.2.2 _ m live

theorem BridgeEntry.old_private (ent : BridgeEntry post prior v room) {regs}
    (table : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    {i} (live : i∈was.keys) (off : i∉footprint root l r A B es)
    (apart : ∀q∈I.points,∀g,prior q g≠i) :
    i∈v.heap.keys ∧ (∀q g,room q g≠i) ∧ ∀f,read v.heap i f=read was i f := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  have preserved (f) : read t.heap i f=read was i f := by
    have rd : read was i f=some (row f) := by simp [FingerTree.Code.read,lk]
    exact (post.privateRows i off _ _ rd).trans rd.symm
  have key : i∈t.heap.keys := Retained.read_live ((preserved 0).trans (show read was i 0=some (row 0) by simp [FingerTree.Code.read,lk]))
  have coords {q} (m : q∈(A++B).map Cell.point) : q∈I.points := by
    simpa [Inputs.points,←table.left,←table.right] using m
  have same (f) : read v.heap i f=read was i f := by
    refine Eq.trans ?_ (preserved f)
    by_cases seven : f=7
    · subst f;exact ent.oldSeven i live key
    · exact ent.foreign i key _ seven (.inr (fun q m => apart q (coords m)))
  refine ⟨Retained.read_live ((same 0).trans (show read was i 0=some (row 0) by simp [FingerTree.Code.read,lk])),?_,same⟩
  intro q g
  rcases ent.roomOrigin q g with ⟨x,m,id⟩|new_|root_
  · rw [id];exact apart x (coords m) g
  · exact fun eq => new_ (eq ▸ key)
  · rw [root_];intro eq;apply off;simp [←eq,footprint]

end DCH.Merger.Physical.PaperReplace
