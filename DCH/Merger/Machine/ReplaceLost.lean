module

public import DCH.Merger.Machine.LostEqualityIndex
public import DCH.Merger.Machine.RetainedCall

/-! Read the two stored equality references at the supplied locator,
then enter the paper's bounded Remove routine on the same source shell.
The equality identifiers, output guards, and input packet survive Remove. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice BridgeCode BypassTable
open Publish (Allocated)
open scoped Classical

/-- The two references for one input side are fields of the locator's
outgoing bridge room. Nil denotes absence, also at a missing neighbor. -/
def equalityReads (d : Bool) : Code :=
  .seq (load 0 2 49) <| .seq (load 49 7 49) <| .seq (load 49 (EqualityIndex.field d false) 50) <|
    .seq (load 49 (EqualityIndex.field d true) 51) (assign (.clear 5))

def startRemove (d : Bool) : Routine R F :=
  .seq 5 ((neighbors d).code 5) (.seq 5 ((equalityReads d).code 5) (Capture.removeBridges d))

theorem equality_reads {s : Mem} {c : Cell} {handle addr} (d : Bool) (e : Bool→Option ℕ)
    (old : s.reg 0=.ptr c.addr) (back : read s.heap c.addr 2=some (.ptr handle))
    (room : read s.heap handle 7=some (.ptr addr)) (stored : ∀ right,
       read s.heap addr (EqualityIndex.field d right)=some (name (e right))) :
    ∃ t,((equalityReads d).code 5).Runs s t 9 s.size ∧ t.heap=s.heap ∧
      t.reg 50=name (e false) ∧ t.reg 51=name (e true) ∧ t.reg 5=.nil ∧ t.reg 49=.ptr addr ∧
      ∀ i, i∉([49,50,51,5] : List Reg) → t.reg i=s.reg i := by
  let a := s.put 49 (.ptr handle)
  let b := a.put 49 (.ptr addr)
  let z := b.put 50 (name (e false))
  let t := (z.put 51 (name (e true))).put 5 .nil
  have one : (load 0 2 49 : Code).exec s=some a := read_exec old back
  have two : (load 49 7 49 : Code).exec a=some b := read_exec rfl room
  have three : (load 49 (EqualityIndex.field d false) 50 : Code).exec b=some z := read_exec rfl (stored false)
  have four : (load 49 (EqualityIndex.field d true) 51 : Code).exec z=some (z.put 51 (name (e true))) :=
    read_exec rfl (stored true)
  have exec : (equalityReads d).exec s=some t := by simp [equalityReads,Script.exec,one,two,three,four];rfl
  refine ⟨t,((equalityReads d).sound 5 exec).1,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i no
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  simp [t,z,b,a,Store.put,no.1,no.2.1,no.2.2.1,no.2.2.2]

/-- Stores proof indices for the handle-to-room map and the contents of its
four equality fields. Reading the index involves no geometric search. -/
def EqualityFields (h : Storage) (room : Point→Bool→ℕ) (slots : Bool→Point→Bool→Option ℕ)
    (xs : Bool→List Cell) : Prop := ∀ d c, c∈xs d → ∀ right,
  read h (room c.point true) (EqualityIndex.field d right)=some (name (slots d c.point right))

/-- The physical occupancy word is determined by the old heap even if the
two proof indices use different descriptions of the same incidence. -/
theorem captured_word {h handle r r' x x'} (a : Capture.Slots h handle r x) (b : Capture.Slots h handle r' x') (g : Bool) :
    Capture.slot (Capture.descriptor (x g) (r g))=Capture.slot (Capture.descriptor (x' g) (r' g)) := by
  have out := Word.ptr.inj (Option.some.inj (a.first.symm.trans b.first))
  have inc := Word.ptr.inj (Option.some.inj (a.second.symm.trans (out ▸ b.second)))
  have same : r=r' := funext fun d => by cases d;exact inc;exact out
  subst r'
  cases ax : x g with
  | none =>
    cases bx : x' g with
    | none => rfl
    | some u => have bad := (a.empty g ax).symm.trans (b.used g u bx).edit;cases Option.some.inj bad
  | some v =>
    cases bx : x' g with
    | none => have bad := (b.empty g bx).symm.trans (a.used g v ax).edit;cases Option.some.inj bad
    | some u => rfl

theorem start_remove_runs {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (ok : I.Legal) (legal : LegalReplace I d p L) (absent : p∉L)
    (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ g,Thread s.heap (roots g) (xs g))
    (loc : Point→ℕ) (sources : SourceLinks s.heap I loc xs) (shown : Doubly s.heap (I.visible.map loc))
    (atlas : Capture.Atlas I xs) (room : Point→Bool→ℕ) (arcs : atlas.Stored s.heap loc room)
    (slots : Bool→Point→Bool→Option ℕ) (eqs : EqualityFields s.heap room slots xs)
    (pivot : s.reg 0=.ptr (loc p)) (newCells : List Cell) :
    ∃ (g : Guards (xs d) I.visible p) (v : SpliceView)
      (P : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset v.old)
      (t : Mem) (ids : List ℕ) (bank : Bool→List BridgeCode.Saved),
      v.old=p ∧ v.fresh=L ∧ v.Valid (I.side d).toFinset ((I.replace d p L).side d).toFinset ∧
      (startRemove d).Runs s t (22+Capture.removeCost d) (s.size+4) ∧ Allocated s.heap t.heap ids ∧ ids.length≤4 ∧
      (∀ a,SavedRows t a (Capture.patched xs d g.before newCells g.after_ a) (bank a)) ∧
      (∀ a,savedPairs (bank a)=P.pairs v d a) ∧ (∀a,∀e∈bank a,e.row∈ids) ∧ t.reg 0=.ptr g.old.addr ∧
      t.reg 1=name (g.left.map loc).getLast? ∧ t.reg 3=name (g.right.map loc).head? ∧
      t.reg 7=word g.before.getLast? ∧ t.reg 8=word g.after_.head? ∧ t.reg 29=s.reg 1 ∧
      t.reg 50=name (slots d p false) ∧ t.reg 51=name (slots d p true) ∧ t.reg 49=.ptr (room p true) ∧ (Capture.bankIds bank).Perm ids ∧
      ∀g,t.reg (Capture.reg g)=Capture.slot (Capture.descriptor (atlas.data p g) (room p g)) := by
  obtain ⟨v,valid,_,_,id,fresh⟩ := legal.splice_view ok absent
  obtain ⟨g,u,entry,h,old,lo,hi,x,y,packet⟩ := neighbors_runs sources shown legal pivot
  have mem : g.old∈xs d := (congrArg (fun ys => g.old∈ys) g.source).mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨w,read_,heap,left,right,zero,room_,keep⟩ := equality_reads d (slots d g.old.point) old
    (h ▸ arcs.backlink d g.old mem) (h ▸ (arcs.slots d g.old mem).first) (h ▸ eqs d g.old mem)
  have hs := heap.trans h
  have points (b : Bool) := (sources.points b).trans (ok.side_canonical b)
  obtain ⟨P,t,ids,bank,remove_,allocated,count,rows,keys,homes,allocatedIDs,atSlots,kept⟩ :=
    Capture.remove_from_atlas_all (id ▸ legal) (id ▸ valid) w xs roots
      (hs ▸ threads) points atlas loc room (hs ▸ arcs) g.old (g.point.trans id.symm)
      g.before g.after_ newCells g.source ((keep 0 (by decide)).trans old) zero
  have sz : u.size=s.size := congrArg (fun k : Storage => k.keys.card) h
  have sw : w.size=s.size := congrArg (fun k : Storage => k.keys.card) hs
  have full := Routine.seq_runs 5 entry (Routine.seq_runs 5 read_ remove_)
  refine ⟨g,v,P,t,ids,bank,id,fresh,valid,full.mono (by omega) (by rw [sw,sz];omega),hs ▸ allocated,count,rows,keys,homes,?_,?_,?_,?_,?_,?_,?_,?_,?_,allocatedIDs,by simpa only [g.point] using atSlots⟩
  all_goals rw [g.point] at left right room_
  all_goals
    first
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans old)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans lo)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans hi)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans x)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans y)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans ((keep _ (by decide)).trans packet)
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans left
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans right
    | exact (kept _ (by unfold Capture.kept; decide) (by decide)).trans room_

end DCH.Merger.Physical.PaperReplace
