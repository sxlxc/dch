module

public import DCH.Merger.Machine.ReplaceFiniteEntry
public import DCH.Merger.Machine.ReplaceGapRetire
public import DCH.Merger.Machine.BridgeSpliceTerminals

/-! The footprint that must survive the searches after a source splice.
This includes the two guards' payloads, even when the primary owner of
an old locator cannot be read off its current source side. -/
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

def SplicePost.publicRow (post : SplicePost was t I d p L root l r A B es xs slots) (j : ℕ) :=
  j∈activeRows root l r (post.chain false) (post.chain true) post.loc ∨ j∈post.pivotRows ∨ j∈bankIds post.bank

theorem SplicePost.public_live (post : SplicePost was t I d p L root l r A B es xs slots)
    {j} (m : post.publicRow j) : j∈t.heap.keys := by
  rcases m with m|m|m
  · obtain ⟨state,same,st⟩ := post.staged
    rw [same]
    exact staged_rows_live st j m
  · obtain ⟨_,sh,pay⟩ := post.retiring
    simp only [SplicePost.pivotRows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact Retained.read_live pay.1
    · obtain ⟨_,lk,_,_⟩ := pay.2
      exact Finmap.mem_of_lookup_eq_some lk
    · exact Retained.read_live sh
  · exact saved_bank_live post.rows (List.mem_toFinset.mpr m)

theorem BridgeEntry.public_live (ent : BridgeEntry post prior v room)
    {j} (m : post.publicRow j) : j∈v.heap.keys := by
  have live := post.public_live m
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  have rd : read t.heap j 8=some (row 8) := by simp [FingerTree.Code.read,lk]
  exact Retained.read_live ((ent.foreign _ live _ (by decide) (.inl (by decide))).trans rd)

theorem SplicePost.current_cell (post : SplicePost was t I d p L root l r A B es xs slots)
    {g c} (m : c∈post.chain g) : c∈post.chain false++post.chain true := by
  cases g
  · exact List.mem_append_left _ m
  · exact List.mem_append_right _ m

theorem SplicePost.public_handle (post : SplicePost was t I d p L root l r A B es xs slots)
    {q} (m : q∈(J).points) : post.publicRow (post.loc q) :=
  .inl (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (post.coord_of_point m))))))

theorem SplicePost.old_handle (post : SplicePost was t I d p L root l r A B es xs slots)
    {q} (m : q∈I.visible) : post.publicRow (post.loc q) := by
  by_cases same : q=p
  · subst q
    exact .inr (.inl (by simp [SplicePost.pivotRows]))
  · exact post.public_handle (retains_input (upperVertices_subset _ (mem_upperChain.mp m)) same)

theorem SplicePost.public_cell (post : SplicePost was t I d p L root l r A B es xs slots)
    {g c} (m : c∈post.chain g) : post.publicRow c.addr ∧ post.publicRow c.base :=
  ⟨.inl (active_cases.mpr (.inr (.inl (List.mem_map_of_mem (post.current_cell m))))),
   .inl (active_cases.mpr (.inr (.inr (.inl (List.mem_map_of_mem (post.current_cell m))))))⟩

theorem SplicePost.public_source (post : SplicePost was t I d p L root l r A B es xs slots)
    {g j} (m : j∈headers l r g::((post.chain g).map Cell.addr++(post.chain g).map Cell.base)) :
    post.publicRow j := by
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl (active_cases.mpr (.inl (by cases g <;> simp [headers])))
  rcases List.mem_append.mp m with m|m
  · obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    exact (post.public_cell h).1
  · obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    exact (post.public_cell h).2

theorem SplicePost.public_bypass (post : SplicePost was t I d p L root l r A B es xs slots)
    {g f j} (m : j∈groupIds (post.bank g) f) : post.publicRow j := by
  apply Or.inr
  apply Or.inr
  cases g <;> cases f <;> simp [bankIds,sideIds,m]

theorem SplicePost.public_old_base (post : SplicePost was t I d p L root l r A B es xs slots)
    {g c} (m : c∈cells g A B) : post.publicRow c.base := by
  by_cases same : g=d
  · subst g
    rw [post.guards.source] at m
    rcases List.mem_append.mp m with m|m
    · exact (post.public_cell (g:=d) (c:=c) (by simp [SplicePost.chain,patched,m])).2
    rcases List.mem_cons.mp m with rfl|m
    · exact .inr (.inl (by simp [SplicePost.pivotRows]))
    · exact (post.public_cell (g:=d) (c:=c) (by simp [SplicePost.chain,patched,m])).2
  · exact (post.public_cell (g:=g) (c:=c) (by simpa [SplicePost.chain,patched,same] using m)).2

theorem BridgeEntry.public_payload (ent : BridgeEntry post prior v room) {regs}
    (old : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    {q j f} (m : q∈I.visible) (field : PayloadField (ent.oldCell q) j f) : post.publicRow j := by
  rcases field with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact post.old_handle m
  have pm := ready_visible_coord old m
  obtain ⟨e,me,_,ae⟩ := old.item pm
  obtain ⟨b,val⟩ := (old.refs e me).1
  obtain ⟨g,c,owner,cb⟩ := val.owned
  have member : c∈cells g A B := by
    change c∈(if g then B else A)
    rw [←old.side g]
    exact List.mem_filterMap.mpr ⟨e,me,owner⟩
  have id := (post.stable q m).trans ae.symm
  have fp : post.loc q∈footprint root l r A B es := by
    rw [id];simp [footprint,List.mem_map_of_mem (f:=Item.addr) me]
  have handle : read v.heap (post.loc q) 0=some (.ptr b) := by
    rw [ent.foreign _ (post.public_live (post.old_handle m)) _ (by decide)
      (.inr (fun z mz a eq => private_ z mz a (eq ▸ fp))), (post.allHandles q pm).2,←ae]
    exact val.primary
  have payload : HasPayload v.heap (ent.oldCell q) := by
    simpa [BridgeEntry.oldCell,m] using (ent.publicRows q m).choose_spec
  have eq := Word.ptr.inj (Option.some.inj (payload.1.symm.trans handle))
  rw [eq,←cb]
  exact post.public_old_base member

theorem BridgeEntry.search_cases (ent : BridgeEntry post prior v room) {regs}
    (old : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    {j} (m : ent.SearchRow j) : post.publicRow j ∨ ∃x g,j=room x g := by
  cases m with
  | source g j m => exact .inl (post.public_source (g:=g) m)
  | bypass g f j m => exact .inl (post.public_bypass m)
  | payload q j f m field => exact .inl (ent.public_payload old private_ m field)
  | handle q m =>
    rcases m with m|⟨g,c,m,rfl⟩
    · exact .inl (post.old_handle m)
    · exact .inl (.inl (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem
        (List.mem_map_of_mem (f:=Cell.point) (post.current_cell m))))))))
  | active q m => exact .inl (post.public_handle m)
  | slot q g => exact .inr ⟨q,g,rfl⟩

theorem BridgeEntry.public_away (ent : BridgeEntry post prior v room)
    (layout : RetirementLayout post prior room)
    {q j} (m : post.publicRow j) (mq : q∈(J).points) (f : Bool) : j≠room q f := by
  have cur := post.coord_of_point mq
  rcases m with m|m|m
  · exact fun eq => ent.private_ q cur f (eq ▸ m)
  · exact layout.separate q cur f j m
  · simp only [bankIds,sideIds,List.mem_append] at m
    rcases m with (m|m)|(m|m) <;> exact ent.bankPrivate _ _ _ m q cur f

theorem BridgeEntry.room_match (ent : BridgeEntry post prior v room)
    (layout : RetirementLayout post prior room)
    {x y} (a : x∈I.points) (b : y∈(J).points)
    {f g} (same : room x f=room y g) : x=y ∧ f=g := by
  by_cases pivot : x=p
  · subst x
    rw [ent.carried p layout.pivot] at same
    exfalso
    apply layout.safe y (post.coord_of_point b) g
    rw [←same]
    cases f <;> simp [SplicePost.retiredRows]
  · exact ent.unique x (post.coord_of_point (retains_input a pivot)) y (post.coord_of_point b) f g same

theorem BridgeEntry.public_away_old (ent : BridgeEntry post prior v room) {regs}
    (old : SharedHandle.Creation.Ready ⟨regs,was⟩ I root l r A B es)
    (legal : LegalReplace I d p L)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint root l r A B es)
    (layout : RetirementLayout post prior room)
    {j} (m : post.publicRow j) (q) (mq : q∈I.points) (f : Bool) : j≠room q f := by
  by_cases pivot : q=p
  · subst q
    rw [ent.carried p layout.pivot]
    have slots_ := atlas_slots_at atlas arcs layout.pivot
    have apart : prior p true≠prior p false := by
      have distinct := layout.distinct
      simp only [SplicePost.retiredRows,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at distinct
      exact Ne.symm distinct.2.2.2.1
    have fp := (post.retirement_layout legal old slots_ apart (private_ p layout.pivot)).2.2.2
    rcases m with m|m|m
    · exact fun eq => post.rooms_private old atlas arcs private_ p layout.pivot f (eq ▸ m)
    · exact fun eq => private_ p layout.pivot f (eq ▸ fp j m)
    · intro eq
      exact layout.banks _ (by rw [eq];cases f <;> simp [SplicePost.retiredRows]) m
  · exact ent.public_away layout m (retains_input mq pivot) f

theorem BridgeEntry.outside_retired (ent : BridgeEntry post prior v room)
    (layout : RetirementLayout post prior room) {j} (a : ¬post.publicRow j) (b : ∀q g,room q g≠j) :
    j∉activeRows root l r (post.chain false) (post.chain true) post.loc ∧ j∉post.retiredRows prior := by
  refine ⟨fun m => a (.inl m),?_⟩
  intro m
  change j∈post.pivotRows++[prior p false,prior p true] at m
  rcases List.mem_append.mp m with m|m
  · exact a (.inr (.inl m))
  rw [←ent.carried p layout.pivot] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  exact m.elim (Ne.symm (b p false)) (Ne.symm (b p true))

end DCH.Merger.Physical.PaperReplace
