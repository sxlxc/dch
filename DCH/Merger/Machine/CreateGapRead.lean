module

public import DCH.Merger.Machine.CreateGapGeometry
public import DCH.Merger.Machine.ReplaceResidentCreate

/-! Read the two contact shells from the native predecessor pair and
the facing source endpoints from their headers, selecting the left/right
source orientation using the current public handle's ownership. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

def getFaces (g : Bool) : Code := .seq (load 44 (SharedHandle.side g) 0) <| .seq (load 36 (SharedHandle.side (!g)) 1) <|
  .seq (load (header g) 8 34) (load (header (!g)) 1 35)
def face : Code := .seq (load 36 3 30) <| .branch (.equal 30 5) (getFaces false) (getFaces true)

theorem get_faces (s : Mem) {g : Bool} {x y a b : Cell} {px py left right : ℕ}
    (l : s.reg 44=.ptr px) (r : s.reg 36=.ptr py) (lp : read s.heap px (SharedHandle.side g)=some (.ptr x.addr))
    (rp : read s.heap py (SharedHandle.side (!g))=some (.ptr y.addr))
    (lh : s.reg (header g)=.ptr left) (rh : s.reg (header (!g))=.ptr right)
    (end_ : read s.heap left 8=some (.ptr a.addr)) (start : read s.heap right 1=some (.ptr b.addr)) :
    (getFaces g).exec s=some ((((s.put 0 (.ptr x.addr)).put 1 (.ptr y.addr)).put 34 (.ptr a.addr)).put 35 (.ptr b.addr)) := by
  let u := s.put 0 (.ptr x.addr)
  let v := u.put 1 (.ptr y.addr)
  let t := v.put 34 (.ptr a.addr)
  have one : (load 44 (SharedHandle.side g) 0 : Code).exec s=some u := read_exec l lp
  have two : (load 36 (SharedHandle.side (!g)) 1 : Code).exec u=some v := read_exec (s:=u) r rp
  have three : (load (header g) 8 34 : Code).exec v=some t := read_exec (s:=v) (by cases g <;> exact lh) end_
  have four : (load (header (!g)) 1 35 : Code).exec t=some (t.put 35 (.ptr b.addr)) := read_exec (s:=t) (by cases g <;> exact rh) start
  simp only [getFaces,Script.exec,one,two,three,four,Option.bind_some]
  rfl

theorem face_run (s : Mem) {I A B g} {loc : Point→ℕ} (e : Ends I (fun b => cells b A B) g) {old dir l r es}
    (ready : Ready old I dir l r A B es) (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (copy_ : ∀i f w,read old.heap i f=some w → read s.heap i f=some w)
    (left : s.reg 44=.ptr (loc e.left.point)) (right : s.reg 36=.ptr (loc e.right.point)) (nil_ : s.reg 5=.nil)
    (roots : ∀b,s.reg (header b)=.ptr (headers l r b)) :
    ∃t,face.exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=.ptr e.left.addr ∧ t.reg 1=.ptr e.right.addr ∧
      t.reg 34=.ptr e.last.addr ∧ t.reg 35=.ptr e.first.addr ∧ t.reg 2=s.reg 2 := by
  have local_ {b : Bool} {c : Cell} (m : c∈cells b A B) :=
    (ready.indexed.refs c.point (List.mem_map_of_mem (f:=Cell.point) (Retained.side_in m)))
  have owner {b : Bool} {c : Cell} (m : c∈cells b A B) : read s.heap (loc c.point) (SharedHandle.side b)=some (.ptr c.addr) := by
    obtain ⟨base,valid⟩ := (local_ m).1
    have rd := valid.shell b
    rw [occurrence_side,partner_eq (ready.order b) m] at rd
    rw [←agree c.point (List.mem_map_of_mem (Retained.side_in m))];exact copy_ _ _ _ rd
  have av := owner e.leftMem
  have bv := owner e.rightMem
  have src (b) : Thread old.heap (headers l r b) (cells b A B) := by cases b;exact ready.roots.leftSource;exact ready.roots.rightSource
  have endPtr : read s.heap (headers l r g) 8=some (.ptr e.last.addr) := by
    have h := (src g).backward.1
    have same : nextAt ((cells g A B).map Cell.addr).reverse .nil=word (cells g A B).getLast? := by
      simp only [←List.map_reverse,nextAt,word,List.head?_map,List.head?_reverse,Option.map_map,Function.comp_def]
    rw [same,e.atLast] at h;exact copy_ _ _ _ h
  have firstPtr : read s.heap (headers l r (!g)) 1=some (.ptr e.first.addr) := by
    have h := (src (!g)).forward.1
    have same : nextAt ((cells (!g) A B).map Cell.addr) .nil=word (cells (!g) A B).head? := by
      simp only [nextAt,word,List.head?_map,Option.map_map,Function.comp_def]
    rw [same,e.atFirst] at h;exact copy_ _ _ _ h
  have gate : read s.heap (loc e.right.point) 3=some (if g then .ptr e.right.addr else .nil) := by
    cases g
    · have off : e.right.point∉I.left := by
        rcases e.gap.2.1 with forward|back
        · exact fun m => forward.2.2.2 (List.mem_toFinset.mpr m)
        · have pt := ready.side_points true ▸ List.mem_map_of_mem (f:=Cell.point) e.rightMem
          exact (back.2.2.2 (List.mem_toFinset.mpr pt)).elim
      obtain ⟨base,valid⟩ := (local_ e.rightMem).1
      have rd := valid.shell false
      have none_ : Partners.partner e.right.point A=none := by
        apply List.find?_eq_none.mpr;intro c mc
        exact fun eq => off (of_decide_eq_true eq ▸ ready.left ▸ List.mem_map_of_mem (f:=Cell.point) mc)
      rw [occurrence_side,show cells false A B=A from rfl,none_] at rd
      rw [←agree e.right.point (List.mem_map_of_mem (Retained.side_in e.rightMem))];exact copy_ _ _ _ rd
    · exact bv
  let flag := if g then Word.ptr e.right.addr else .nil
  let u := s.put 30 flag
  let t := (((u.put 0 (.ptr e.left.addr)).put 1 (.ptr e.right.addr)).put 34 (.ptr e.last.addr)).put 35 (.ptr e.first.addr)
  have ck : (load 36 3 30 : Code).exec s=some u := read_exec right gate
  have run : (getFaces g).exec u=some t := get_faces u left right av bv (by cases g <;> exact roots _) (by cases g <;> exact roots _) endPtr firstPtr
  refine ⟨t,?_,rfl,?_,?_,?_,rfl,rfl⟩
  · cases g <;> simp only [face,Script.exec,ck,Option.bind_some,Comparison.target,show u.reg 5=.nil from nil_,
      show u.reg 30=flag from rfl,flag,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,decide_false,decide_true,run]
  all_goals simp [t,Store.put]

end DCH.Merger.Physical.PaperReplace.GapCreate
