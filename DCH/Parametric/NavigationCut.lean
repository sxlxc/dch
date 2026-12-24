module

public import DCH.Parametric.NavigationChildren
import Mathlib.Tactic

/-! Split a durable child sequence at its physical degree counter.
The operation severs one next pointer. Both sublists retain all of
their original addresses and descriptor fields. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCut
open PointerMachine HeapFrame BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationChildren (Mem Code Cell Spine RowsAt cells start cellRow)
open scoped Classical

def begin_ : Code := ops [.read 45 3 46,.read 46 4 17,.assignment (.copy 17 20),.assignment (.constant 1 23),
  .assignment (.arithmetic .sub 26 23 21)]
def follow : Code := ops [.read 20 1 20,.assignment (.arithmetic .sub 21 23 21)]
def loop := Routine.repeatWhile (.less 22 21) 0 (follow.code 0)
def split : Code := ops [.read 20 1 17,.assignment (.clear 24),.write 20 1 24]
def init := Script.seq begin_ (set 22 0)
def program := Routine.seq 0 (init.code 0) (.seq 0 loop (split.code 0))

private theorem walk (s : Mem) (bs : List Cell) (c : Cell) (tail : List Cell)
    (chain : RowsAt s.heap (bs++c::tail)) (cur : s.reg 20=start (bs++c::tail))
    (count : s.reg 21=.scalar (bs.length:ℝ)) (zero : s.reg 22=.scalar 0) (one : s.reg 23=.scalar 1) :
    ∃ t,loop.Runs s t (6*bs.length+1) s.size ∧ t.reg 20=.ptr c.address ∧ t.heap=s.heap ∧
      ∀ j : Fin 47,j≠20 → j≠21 → t.reg j=s.reg j := by
  induction bs generalizing s with
  | nil =>
    have done_ : (Comparison.less 22 21).target s=some false := by simp [Comparison.target,count,zero]
    exact ⟨s,(Routine.while_done (reg:=0) (body:=follow.code 0) done_).mono (by decide) le_rfl,cur,rfl,fun _ _ _=>rfl⟩
  | cons b bs ih =>
    let m := (s.put 20 (start (bs++c::tail))).put 21 (.scalar (bs.length:ℝ))
    have yes : (Comparison.less 22 21).target s=some true := by simp [Comparison.target,count,zero];positivity
    have step : follow.exec s=some m := by
      simp [follow,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,cur,chain.1,one,count,m,Store.put,Function.update,start,cellRow]
    obtain ⟨t,run,found,same,pass⟩ := ih m chain.2 rfl rfl zero one
    have whole := Routine.while_step yes (follow.sound 0 step).1 run
    refine ⟨t,whole.mono ?_ ?_,found,same,?_⟩
    · change 4+2+(6*bs.length+1)≤6*(b::bs).length+1;simp;omega
    · change max (max s.size s.size) (max s.size s.size)≤s.size;omega
    · intro j ne n;exact (pass _ ne n).trans (by simp [m,Store.put,Function.update_of_ne,ne,n])

private theorem left {h k : Rows 6} (bs : List Cell) (c : Cell) (tail : List Cell) (src : Spine h (bs++c::tail))
    (patched : k.lookup c.address=some (cellRow c.descriptor .nil)) (frame : ∀j≠c.address,k.lookup j=h.lookup j) :
    RowsAt k (bs++[c]) := by
  induction bs with
  | nil => exact ⟨patched,trivial⟩
  | cons b bs ih =>
    have sub : Spine h (bs++c::tail) := ⟨(List.nodup_cons.mp src.unique).2,src.chain.2⟩
    have absent := (List.nodup_cons.mp src.unique).1
    have mem : c.address∈cells (bs++c::tail) := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
    have eq : start (bs++[c])=start (bs++c::tail) := by cases bs <;> rfl
    refine ⟨?_,ih sub⟩
    change k.lookup b.address=some (cellRow b.descriptor (start (bs++[c])))
    rw [eq];exact (frame b.address (fun eq => absent (eq.symm ▸ mem))).trans src.chain.1

private theorem right {h : Rows 6} (bs : List Cell) (c : Cell) (tail : List Cell) (src : RowsAt h (bs++c::tail)) :
    h.lookup c.address=some (cellRow c.descriptor (start tail)) ∧ RowsAt h tail := by
  induction bs with
  | nil => exact src
  | cons b bs ih => exact ih src.2

theorem split_runs (s : Mem) (bs : List Cell) (c : Cell) (tail : List Cell) (r d : ℕ)
    (src : Spine s.heap (bs++c::tail)) (page : ∃ row,s.heap.lookup r=some row ∧ row 3=.ptr d)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=start (bs++c::tail))
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar ((bs.length+1:ℕ):ℝ)) :
    ∃ t,program.Runs s t (6*bs.length+24) s.size ∧ t.size=s.size ∧ t.heap.keys=s.heap.keys ∧
      Spine t.heap (bs++[c]) ∧ Spine t.heap tail ∧ t.reg 17=start tail ∧ t.reg 45=.ptr r ∧ t.reg 46=.ptr d ∧ t.reg 26=s.reg 26 ∧
      (∀j≠c.address,t.heap.lookup j=s.heap.lookup j) ∧
      Arena.clearedRows t.heap (cells (bs++c::tail))=Arena.clearedRows s.heap (cells (bs++c::tail)) := by
  obtain ⟨p,pr,link⟩ := page
  obtain ⟨desc,dr,list⟩ := head
  let hd := start (bs++c::tail)
  let b := ((((s.put 46 (.ptr d)).put 17 hd).put 20 hd).put 23 (.scalar 1)).put 21 (.scalar (bs.length:ℝ))
  let m := b.put 22 (.scalar 0)
  have prep : begin_.exec s=some b := by
    simp [begin_,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,dest,pr,link,dr,list,degree,hd,b,Store.put,Function.update]
  have initial : init.exec s=some m := by simp [init,Script.exec,prep,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,m]
  obtain ⟨u,run,found,same,pass⟩ := walk m bs c tail src.chain rfl rfl rfl rfl
  obtain ⟨rd,tail_⟩ := right bs c tail src.chain
  let t : Mem := ⟨Function.update (Function.update u.reg 17 (start tail)) 24 .nil,u.heap.insert c.address (cellRow c.descriptor .nil)⟩
  have change_ : Function.update (cellRow c.descriptor (start tail)) 1 .nil=cellRow c.descriptor .nil := by funext j;fin_cases j <;> rfl
  have uh : u.heap=s.heap := same
  have ev : split.exec u=some t := by
    simp [split,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,t,found,Function.update,show u.heap.lookup c.address=_ from uh ▸ rd,
      show cellRow c.descriptor (start tail) 1=start tail from rfl,change_]
  have other (j) (ne : j≠c.address) : t.heap.lookup j=s.heap.lookup j := (Finmap.lookup_insert_of_ne _ ne).trans (congrArg _ uh)
  have tk : t.heap.keys=s.heap.keys := by
    ext j;by_cases eq : j=c.address
    · subst j;simp [t,Finmap.mem_keys,Finmap.mem_of_lookup_eq_some rd]
    · simp only [Finmap.mem_keys,←Finmap.lookup_isSome,other _ eq]
  have ds := src.unique
  have pieces : cells (bs++c::tail)=cells (bs++[c])++cells tail := by simp [cells,List.append_assoc]
  rw [pieces,List.nodup_append] at ds
  have lhs : Spine t.heap (bs++[c]) := ⟨ds.1,left bs c tail src (Finmap.lookup_insert _) other⟩
  have rhs : Spine t.heap tail := ⟨ds.2.1,tail_.move (fun b mem => other _ (fun eq => ds.2.2 _ (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
    _ (List.mem_map_of_mem mem) eq.symm))⟩
  have full := Routine.seq_runs 0 (init.sound 0 initial).1 (Routine.seq_runs 0 run (split.sound 0 ev).1)
  have us : u.size=s.size := congrArg (fun hp : Rows 6 => hp.keys.card) uh
  refine ⟨t,full.mono ?_ ?_,congrArg Finset.card tk,tk,lhs,rhs,rfl,(pass 45 (by decide) (by decide)).trans dest,pass 46 (by decide) (by decide),pass 26 (by decide) (by decide),other,?_⟩
  · change 12+1+(6*bs.length+1+1+6)≤6*bs.length+24;omega
  · change max s.size (max s.size u.size)≤s.size;omega
  · apply Finmap.ext_lookup;intro j;rw [Arena.clearedRows_lookup,Arena.clearedRows_lookup]
    split <;> rename_i mem
    · rfl
    · exact other j (fun eq => mem (eq ▸ List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)))

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCut
