module

public import DCH.Merger.Machine.ReplaceCertificateCommit

/-! The finite comparison produces the inputs of the pointer
dispatcher. No row in its changed lists aliases a surviving ray,
a private room, the ray directory or any public source record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

variable {k : Mem} {P : Set ℕ} {prev : ℕ} {stamps : Stamps} {pub : Point→EndRow}
local notation "fixed" => List.toFinset (Inputs.side J (!d))

variable {pass : Committed I (J) d s k P prev stamps pub lost born}
  {rows : ent.Boundaries s dir addr pub}

theorem Committed.avoids (pass : Committed I (J) d s k P prev stamps pub lost born)
    (rows : ent.Boundaries s dir addr pub) {i} (live : i∈v.heap.keys)
    (distinct : ∀z∈finiteTags I,i≠addr z) : i∉addresses (lost++born) := by
  intro hit
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp hit
  rcases List.mem_append.mp m with a|b
  · exact distinct _ (pass.removed a) ((pass.named _ m).trans (rows.located _ (pass.removed a)))
  · exact (pass.fresh rows r b).1 live

theorem Committed.fields (pass : Committed I (J) d s k P prev stamps pub lost born)
    (rows : ent.Boundaries s dir addr pub)
    (old_ : ent.ProtectedEvents dir addr)
    (inj : Set.InjOn addr I.eventSet)
    (layout : ent.CommitLayout dir addr P prev stamps) :
    ent.CertificateFrame k dir addr ∧ (∀i,read k.heap dir (rayField i)=read v.heap dir (rayField i)) := by
  have pub (j) (m : post.publicRow j) (f) : read k.heap j f=read v.heap j f := by
    obtain ⟨outside,ne,free⟩ := layout.public_ j m
    have away := pass.avoids rows (ent.public_live m) (fun z mz eq =>
      (old_.event z (Finset.mem_filter.mp mz).1).2.2.1 (eq ▸ m))
    exact (pass.writes.frame _ f (.inl outside) (.inl ne) (.inl free) (.inl away)).trans (rows.frame.public_ j m f)
  have directory (f) : read k.heap dir f=read s.heap dir f := by
    obtain ⟨outside,ne,free⟩ := layout.directory
    have away := pass.avoids rows old_.directory.1 (fun z mz =>
      Ne.symm (old_.event z (Finset.mem_filter.mp mz).1).2.1)
    exact pass.writes.frame _ f (.inl outside) (.inl ne) (.inl free) (.inl away)
  refine ⟨⟨pub,?_,?_,fun i => (directory _).trans (rows.frame.directory i),?_⟩,
    fun i => (directory _).trans (rows.fingers i)⟩
  · intro q g f mf
    have slot := layout.rooms q
    have away := pass.avoids rows (ent.allRooms q g)
      (fun z mz => (old_.event z (Finset.mem_filter.mp mz).1).2.2.2.1 q g)
    refine Eq.trans (pass.writes.frame _ _ ?_ (.inl (slot.2 g)) (.inr ?_) (.inl away)) (rows.frame.slots q g f mf)
    · rcases mf with small|⟨rfl,_⟩
      · exact .inr (.inl small)
      · exact .inl slot.1
    · rintro rfl;rcases mf with small|⟨_,bad⟩ <;> contradiction
  · intro z mz f mf
    obtain ⟨outside,ne⟩ := layout.events z mz
    refine Eq.trans (pass.writes.frame _ _ (.inl outside) (.inl ne) (.inr ?_) ?_) (rows.frame.event z mz f mf)
    · rintro rfl;rcases mf with a|⟨_,b⟩ <;> contradiction
    · rcases mf with fmem|⟨ray,_⟩
      · exact .inr (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at fmem
          rcases fmem with rfl|rfl|rfl|rfl <;> decide)
      · refine .inl (pass.avoids rows (old_.event z mz).1 ?_)
        intro x mx eq
        obtain ⟨m,t⟩ := Finset.mem_filter.mp mx
        exact ray ((congrArg Tagged.tag (inj mz m eq)).trans t)
  · intro i mi
    exact (pass.ports i (by rintro hit;rcases (show i=20 ∨ i=42 by simpa using hit) with rfl|rfl <;> contradiction)).trans
      (rows.frame.ports i mi)

theorem Committed.marked (pass : Committed I (J) d s k P prev stamps pub lost born)
    (rows : ent.Boundaries s dir addr pub) (rep : before_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (ex : exclusive I)
    (packet : PublicBases I xs dir addr) (layout : ent.CommitLayout dir addr P prev stamps) :
    ent.MarkedDelta k dir addr old lost born ∧ (∀i,read k.heap dir (rayField i)=read v.heap dir (rayField i)) := by
  obtain ⟨_,tab⟩ := rep.ready
  have old_ := ent.protected_events tab legal gp ex rep.events packet
  obtain ⟨frame,fingers⟩ := pass.fields rows old_ rep.events.finite.unique layout
  refine ⟨⟨frame,pass.delta,?_,pass.stream,fun r m => (pass.fresh rows r m).1,?_⟩,fingers⟩
  · intro r m
    exact (pass.named _ (List.mem_append_left _ m)).trans (rows.located _ (pass.removed m))
  · intro r m
    obtain ⟨absent,⟨q,id,meet,pair,a,b,c,d_⟩⟩ := pass.fresh rows r m
    have outside := pass.writes.outside r (List.mem_append_right _ m)
    have same (f : Fin 9) (one : f≠1) (four : f≠4) (eight : f≠8) :=
      pass.writes.frame r.1 f (.inl outside) (.inr one) (.inr eight) (.inr ⟨one,four⟩)
    refine ⟨q,id,⟨?_,?_,?_,?_,?_⟩,meet,pair,?_⟩
    · rw [id];exact (same _ (by decide) (by decide) (by decide)).trans a
    · rw [id];exact (same _ (by decide) (by decide) (by decide)).trans b
    · rw [id];exact (same _ (by decide) (by decide) (by decide)).trans c
    · rw [id];exact (same _ (by decide) (by decide) (by decide)).trans d_
    · intro i
      have member : ∃g,q.cells i∈post.chain g := by
        fin_cases i <;> first
        | exact ⟨false,pair.left.members.1⟩
        | exact ⟨false,pair.left.members.2⟩
        | exact ⟨true,pair.right.members.1⟩
        | exact ⟨true,pair.right.members.2⟩
      obtain ⟨g,mc⟩ := member
      apply payload_fields (Chain.hasPayload (ent.scene.sources g).cells mc)
      intro j f mf
      rcases mf with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact frame.public_ _ (post.public_cell mc).1 f
      · exact frame.public_ _ (post.public_cell mc).2 f
    · intro x g eq
      exact absent ((eq.trans id) ▸ ent.allRooms x g)

end DCH.Merger.Physical.PaperReplace
