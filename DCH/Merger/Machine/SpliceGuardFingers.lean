module

public import DCH.Merger.Machine.ApplyGuardFingers
import Mathlib.Tactic

/-! Transfer the persistent certificate archive through source retirement,
and load both clipped-neighbor fingers from the saved shell addresses.
The changed-window roof and the pointers refer to the same splice view. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GuardFingers
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode Overlay GuardIndex
open scoped Classical

variable {S V : Finset Point} {G : Finset Shortcut}
local notation "End" => SiteEnd S V G
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "RRow" => GuardSeek.Row S V G

theorem thread_copy {h k d loc} {rows : List RRow} (t : GuardSeek.Thread h d loc rows)
    (frame : ∀r∈rows,∀f w,read h r.addr f=some w → read k r.addr f=some w) : GuardSeek.Thread k d loc rows := by
  induction rows with
  | nil => trivial
  | cons r rows ih => exact ⟨frame r List.mem_cons_self _ _ t.1,frame r List.mem_cons_self _ _ t.2.1,
      ih t.2.2 (fun b hb => frame b (.tail _ hb))⟩

def transport {was t I editSide p L dir l r A B es xs slots}
    (post : SplicePost was t I editSide p L dir l r A B es xs slots)
    {d : Bool} {Q : Finset C} {X : Finset E} {rows : List RRow} {loc : End→ℕ}
    (side : Side was d Q X rows loc (cells editSide A B))
    (away : ∀z∈rows,z.addr∉footprint dir l r A B es)
    (inc : ∀a∈side.incidences,a.1∉footprint dir l r A B es) : Side t.heap d Q X rows loc (post.guards.before++post.guards.after_) := by
  refine ⟨side.archive,thread_copy side.thread (fun a hm => post.privateRows _ (away _ hm)),side.incidences,
    fun a hm => post.privateRows _ (inc _ hm) _ _ (side.fingers _ hm),?_⟩
  intro c hm
  have on_ : c∈cells editSide A B := by
    rw [post.guards.source];rcases List.mem_append.mp hm with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  obtain ⟨i,m,rd⟩ := side.attached c on_
  exact ⟨i,m,post.navigation c hm _ (by cases d <;> simp [sourceField]) _ rd⟩

/-- The marked projection is exactly the point of the clipped roof on the
source column. Its column selects the same outward suffix for a submerged
neighbor, a retained strict clipped vertex, or a coincident marker. -/
theorem projection_roof {T : Finset Point} {H : Finset Shortcut} {z : MarkedVertex} (marked : z.Valid H) (at_ : z.p∈upperVertices T)
    (apart : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    z.project=(z.p.1,roof (UpperChain (discretize T H)) z.p.1) := by
  have inside := z.project_mem marked at_ apart
  rw [←discretize_exact] at inside
  obtain ⟨range,le⟩ := closure_iff_roof.mp inside
  rw [z.project_x] at range le
  have top := (closure_iff_roof (S:=discretize T H) (p:=(z.p.1,roof (UpperChain (discretize T H)) z.p.1))).mpr ⟨range,le_rfl⟩
  rw [discretize_exact] at top
  exact Prod.ext z.project_x (le.antisymm (z.projection_top marked at_ top rfl))

/-- At each saved source-neighbor column, Apply Shortcuts computes the
actual projected point on its local new roof. -/
theorem applied_at {S V T : Finset Point} {G : Finset Shortcut} (c : ApplyShortcuts.Cursor) (L : List Point)
    (old : ApplyShortcuts.Rep S V G c.chain) (valid : (c.view L).Valid V T)
    (shrink : upperClosure T⊆upperClosure V) (d : Bool) (p : Point) (at_ : Capture.chosen (c.view L) d=some p) :
    let out := ApplyShortcuts.apply c L
    let a := c.owners L
    (a.mark p).project=(p.1,roof out.roof p.1) ∧
    roof out.roof p.1=roof (UpperChain (discretize T (SpliceView.retain G out.discard))) p.1 ∧
    out.visits≤15*(L.length+2)+4 := by
  let v := c.view L
  let a := c.owners L
  have member : p∈v.patch := by
    cases d
    · exact List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr at_))
    · exact List.mem_append_right _ (Option.mem_toList.mpr at_)
  have reg := ApplyShortcuts.apply_correct c L old valid shrink
  have own := a.mark_valid (c.correct L old) valid shrink old.separate p member
  have global : p∈upperVertices T := mem_upperChain.mp (valid.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ member))
  have dis : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) :=
    fun _ i _ j ne => (old.separate i j ne).mono (fun _ m => shrink m) (fun _ m => shrink m)
  have projected := projection_roof own global dis
  have span : Spans v.patch p.1 := ⟨⟨p,member,le_rfl⟩,p,member,le_rfl⟩
  have actual := (a.array_correct (c.correct L old) valid shrink old.separate).2.1 p.1 span
  exact ⟨projected.trans (congrArg (fun y => (p.1,y)) actual.symm),reg.2.2.2.2.1 _ span,reg.2.2.2.2.2.1⟩

theorem after_splice {was t I editSide p L dir l r A B es xs slots}
    (post : SplicePost was t I editSide p L dir l r A B es xs slots)
    {Q : Finset C} {X : Finset E} {rows : Bool→List RRow} {loc : End→ℕ}
    (old : ∀ d, Side was d Q X (rows d) loc (cells editSide A B))
    (away : ∀d z,z∈rows d → z.addr∉footprint dir l r A B es)
    (inc : ∀d a,a∈(old d).incidences → a.1∉footprint dir l r A B es) :
    ∃ u,(loadPair.code 5).Runs t u 11 t.size ∧ u.heap=t.heap ∧
      (∀ d x,Capture.chosen post.view d=some x →
        let wing := GuardSeek.outward d (rows d) x.1
        ((slots editSide p d).isNone → u.reg (outputReg d)=GuardSeek.head wing) ∧
        GuardSeek.Thread u.heap d loc wing ∧ GuardSeek.Indexed d Q X wing x.1) ∧
      ∀ i : Reg,i≠56 → i≠57 → u.reg i=t.reg i := by
  let c := Capture.nearAt post.guards.before post.guards.after_
  have memb (d : Bool) (q : Cell) (hq : q∈c d) : q∈post.guards.before++post.guards.after_ := by
    cases d <;> first
      | exact List.mem_append_left _ (List.mem_of_getLast? hq)
      | exact List.mem_append_right _ (List.mem_of_mem_head? hq)
  have arg (d : Bool) : t.reg (inputReg d)=BridgeCode.word (c d) := by
    cases d <;> first | exact post.ports.2.2.1 | exact post.ports.2.2.2.1
  have lost (d : Bool) : t.reg (lostReg d)=BridgeCode.name (slots editSide p d) := by
    cases d <;> first | exact post.ports.2.2.2.2.1 | exact post.ports.2.2.2.2.2.1
  obtain ⟨u,run,heap,ptr,geom,other⟩ := load_pair t (fun d => transport post (old d) (away d) (inc d))
    c _ memb arg lost post.ports.2.2.2.2.2.2.2.2.2.1
  refine ⟨u,run,heap,?_,other⟩
  intro d x hx
  have at_ : (c d).map Cell.point=some x := (post.neighbors d).trans hx
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨th,idx⟩ := geom d q hq
  exact ⟨fun none_ => by simpa [suffix,hq] using ptr d (by simpa using none_),th,idx⟩

end DCH.Merger.Physical.PaperReplace.GuardFingers
