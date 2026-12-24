module

public import DCH.Merger.Machine.ClippedMarkPacket
public import DCH.Merger.Machine.ClippedResident
import Mathlib.Tactic

/-! Read the three old shortcut candidates before rewriting any occurrence.
The removed pivot's saved private room survives source staging. The other
two lookups follow the actual neighboring source shells. At a missing
end the algorithm duplicates the center candidate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def markOwner (d : Bool) (src dst : Reg) : Code :=
  .seq (load src 8 dst) <| .seq (load dst (sourceField d) dst) (load dst 1 dst)

def neighborOwner (d : Bool) (src dst : Reg) : Code :=
  .branch (.equal src 5) (assign (.copy 161 dst)) <|
    .seq (load src 2 dst) <| .seq (load dst 7 dst) (markOwner d dst dst)

def readAnchors (d : Bool) : Code :=
  .seq (markOwner d 49 161) <| .seq (neighborOwner d 7 160) (neighborOwner d 8 162)

def StoredOwner (d : Bool) (h : Storage) (room : ℕ) (w : Word) : Prop :=
  ∃ book mark,read h room 8=some (.ptr book) ∧ read h book (sourceField d)=some (.ptr mark) ∧ read h mark 1=some w

theorem Mark.storedOwner {h d room v get address loc} (r : Mark h d room v get address loc) :
    StoredOwner d h room (name (v.owner.map address)) := ⟨_,_,r.reference,r.entry,r.owner⟩

theorem markOwner_exec (d : Bool) (s : Mem) (src dst : Reg) {room w}
    (p : s.reg src=.ptr room) (rows : StoredOwner d s.heap room w) :
    (markOwner d src dst).exec s=some (s.put dst w) := by
  obtain ⟨book,m,b,r,k⟩ := rows
  let u := s.put dst (.ptr book)
  let v := u.put dst (.ptr m)
  have a : (load src 8 dst : Code).exec s=some u := read_exec p b
  have a' : (load dst (sourceField d) dst : Code).exec u=some v := read_exec (by simp [u,Store.put]) r
  have a'' : (load dst 1 dst : Code).exec v=some (v.put dst w) := read_exec (by simp [v,Store.put]) k
  simp only [markOwner,Script.exec,a,Option.bind_some,a',a'',Option.some.injEq]
  simp [v,u,Store.put,Function.update_idem]

def AtNeighbor (d : Bool) (h : Storage) (shell : Option Cell) (center w : Word) : Prop :=
  match shell with
  | none => w=center
  | some c => ∃ handle room,read h c.addr 2=some (.ptr handle) ∧ read h handle 7=some (.ptr room) ∧ StoredOwner d h room w

theorem neighborOwner_exec (d : Bool) (s : Mem) (src dst : Reg) {shell center w}
    (p : s.reg src=word shell) (old : s.reg 161=center) (nul : s.reg 5=.nil) (rows : AtNeighbor d s.heap shell center w) :
    (neighborOwner d src dst).exec s=some (s.put dst w) := by
  cases shell with
  | none => simpa [neighborOwner,Script.exec,Comparison.target,p,word,nul,assign,Atom.exec,Assignment.eval,old] using congrArg (fun a => some (s.put dst a)) rows.symm
  | some c =>
    obtain ⟨handle,room,back,root,owner⟩ := rows
    have at_ : s.reg src=.ptr c.addr := p
    let u := s.put dst (.ptr handle)
    let v := u.put dst (.ptr room)
    have a : (load src 2 dst : Code).exec s=some u := read_exec at_ back
    have b : (load dst 7 dst : Code).exec u=some v := read_exec (by simp [u,Store.put]) root
    have read_ := markOwner_exec d v dst dst (by simp [v,Store.put]) owner
    simp only [neighborOwner,Script.exec,Comparison.target,at_,nul,reduceCtorEq,decide_false,Option.bind_some,Bool.false_eq_true,↓reduceIte,a,b,read_,Option.some.injEq]
    simp [v,u,Store.put,Function.update_idem]

variable {was : Storage} {s : Mem} {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
  {dir lh rh : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)

private theorem neighbor_staged (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (right : Bool) {cell : Cell} (near : cell∈Capture.nearAt post.guards.before post.guards.after_ right) :
    read s.heap cell.addr 2=some (.ptr (post.loc cell.point)) ∧ cell∈A++B := by
  have side : cell∈post.guards.before ∨ cell∈post.guards.after_ := by
    cases right
    · exact .inl (List.mem_of_getLast? near)
    · exact .inr (List.mem_of_mem_head? near)
  have old : cell∈cells d A B := post.guards.source ▸ side.elim (List.mem_append_left _) (fun h => List.mem_append_right _ (.tail _ h))
  let ys := Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_
  have edited : cell∈ys d := by
    simp only [ys,Capture.patched,ite_true,List.mem_append]
    tauto
  have all_ : cell∈ys false++ys true := by cases d <;> first | exact List.mem_append_left _ edited | exact List.mem_append_right _ edited
  obtain ⟨m,heap,st⟩ := post.staged
  obtain ⟨side,found⟩ := st.member all_
  exact ⟨heap ▸ (st.refs _ (List.mem_map_of_mem all_)).2.1 side cell found,Retained.side_in old⟩

/-- From the actual splice exit ports and the old resident index, recover
the three candidates for the replacement's geometric Apply Shortcuts. -/
theorem read_anchors (post : SplicePost was s I d pivot L dir lh rh A B es xs slots)
    (c : ApplyShortcuts.Cursor) (view : c.view L=post.view) {H}
    (index : Resident was d V H c.chain (locate es) (footprint dir lh rh A B es)) :
    ∃ t,((readAnchors d).code 5).Runs s t (readAnchors d).cost s.size ∧ t.heap=s.heap ∧ ready t (c.owners L) index.address ∧
      ∀j : Reg,j∉([160,161,162] : List Reg) → t.reg j=s.reg j := by
  have stored (v : MarkedVertex) (mem : v∈c.chain) : StoredOwner d s.heap (index.room v.p) (name (v.owner.map index.address)) := by
    have row := (index.mark _ mem).copy (fun i hi => post.privateRows i (index.privateMarks _ mem i hi))
    exact row.storedOwner
  have oldPoint : c.center.p=pivot := (congrArg SpliceView.old view).trans post.old
  have centerMem : c.center∈c.chain := by simp [ApplyShortcuts.Cursor.chain]
  obtain ⟨j,point,port⟩ := post.oldRoom
  have root := index.roots _ centerMem
  rw [←oldPoint] at point
  have id := Word.ptr.inj (Option.some.inj (point.symm.trans root))
  let center := name (c.center.owner.map index.address)
  let near (r : Bool) := Capture.nearAt post.guards.before post.guards.after_ r
  let mark (r : Bool) := if r then c.right else c.left
  let w (r : Bool) := name (((mark r).getD c.center).owner.map index.address)
  have neighbors (r : Bool) : AtNeighbor d s.heap (near r) center (w r) := by
    have pts : (near r).map Cell.point=(mark r).map MarkedVertex.p := by
      have eq := post.neighbors r
      rw [←view] at eq
      cases r <;> exact eq
    cases at_ : near r with
    | none =>
      have empty : mark r=none := by simpa only [at_,Option.map_none,eq_comm (a:=none),Option.map_eq_none_iff] using pts
      simp only [AtNeighbor,w,empty,Option.getD_none,center]
    | some z =>
      cases h : mark r with
      | none => simp [at_,h] at pts
      | some v =>
        have val : z.point=v.p := by simpa only [at_,h,Option.map_some,Option.some.injEq] using pts
        have mem : v∈c.chain := by cases r <;> simp_all [mark,ApplyShortcuts.Cursor.chain]
        obtain ⟨back,public_⟩ := neighbor_staged post r at_
        have relay := (post.allHandles z.point (List.mem_map_of_mem public_)).2 7
        have room := index.roots v mem
        rw [←val] at room
        exact ⟨_,index.room v.p,back,by simpa only [val] using relay.trans room,by simpa only [w,h,Option.getD_some] using stored v mem⟩
  let a := s.put 161 center
  let b := a.put 160 (w false)
  let t := b.put 162 (w true)
  have one : (markOwner d 49 161).exec s=some a := markOwner_exec _ _ _ _ (id ▸ port) (stored _ centerMem)
  have two : (neighborOwner d 7 160).exec a=some b := neighborOwner_exec _ _ _ _ post.ports.2.2.1 rfl post.ports.2.2.2.2.2.2.2.2.2.1 (neighbors false)
  have three : (neighborOwner d 8 162).exec b=some t := neighborOwner_exec _ _ _ _ post.ports.2.2.2.1 rfl post.ports.2.2.2.2.2.2.2.2.2.1 (neighbors true)
  have ok : (readAnchors d).exec s=some t := by simp only [readAnchors,Script.exec,one,Option.bind_some,two,three]
  refine ⟨t,((readAnchors d).sound 5 ok).1,rfl,⟨rfl,rfl,rfl,post.ports.2.2.2.2.2.2.2.2.2.1⟩,?_⟩
  intro j safe;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  simp [t,b,a,Store.put,safe]

end DCH.Merger.Physical.PaperReplace.ClippedLookup
