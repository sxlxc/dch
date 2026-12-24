module

public import DCH.Columns.TreeSpliceDescent
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Concatenate the children of a removed red-black node. Both loops run
on the original heap, stop in linear time in the two spine depths, and
leave every record outside the two trees intact. -/
@[expose] public section
noncomputable section
namespace DCH.Columns.TreeMachine
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode RBColor
open scoped Classical

def emptyLeft : Code := ops [.assignment (.copy 8 0),.assignment (.constant 1 12)]
def joinVisit : Code := .branch (.equal 0 15) emptyLeft (.branch (.equal 8 15) finishSearch advance)
def joinDescent : Routine 16 4 := .repeatWhile descentTest 0 (joinVisit.code 0)

structure JoinedPath (s u : Mem) (l r : Tree) (fs : List JoinFrame) (t : Tree) (ts : List JoinFrame) : Prop where
  zipper : Zipper u t (encoded ts)
  value : joinRecover ts t=joinRecover fs (l.append r)
  count : ts.length≤fs.length+(l.depth+r.depth)
  own : stackNames (encoded ts)∪names t=stackNames (encoded fs)∪names l∪names r
  outside : Outside s.heap u.heap (names l∪names r)
  saved : ∀ j : Fin 16, 5≤j.val → j≠8 → j≠9 → j≠12 → u.reg j=s.reg j
  size : u.size=s.size

private theorem join_end {s m : Mem} {l r fs t} (run : joinVisit.exec s=some m)
    (flag : s.reg 12=.nil) (zero : s.reg 15=.nil) (stopped : m.reg 12=.scalar 1) (nilreg : m.reg 15=.nil)
    (post : JoinedPath s m l r fs t fs) :
    ∃ u t' ts, joinDescent.Runs s u ((joinVisit.cost+2)*(l.depth+r.depth+1)+1) s.size ∧ JoinedPath s u l r fs t' ts := by
  have start : descentTest.target s=some true := by simp [descentTest,Comparison.target,flag,zero]
  have end_ : descentTest.target m=some false := by simp [descentTest,Comparison.target,stopped,nilreg]
  have walk := Routine.while_step start (joinVisit.sound 0 run).1 (Routine.while_done (reg:=0) (body:=joinVisit.code 0) end_)
  have enough := Nat.mul_le_mul_left (joinVisit.cost+2) (show 1≤l.depth+r.depth+1 by omega)
  exact ⟨m,t,fs,walk.mono (by omega) (by simp [post.size]),post⟩

private theorem move_exists {l r : Tree} (hl : l≠.nil) (hr : r≠.nil) : ∃ a b f, JoinMove l r a b f := by
  cases l with
  | nil => contradiction
  | node c a x b =>
    cases r with
    | nil => contradiction
    | node k d y e =>
      cases c <;> cases k <;> first
        | exact ⟨_,_,_,JoinMove.pair ..⟩ | exact ⟨_,_,_,JoinMove.left ..⟩ | exact ⟨_,_,_,JoinMove.right ..⟩

private theorem root_live {t : Tree} (ok : t≠.nil) : root t≠.nil := by cases t <;> simp_all [root]

theorem joinDescent_runs (s : Mem) (l r : Tree) (fs : List JoinFrame)
    (zip : Two s l r (encoded fs)) (flag : s.reg 12=.nil) (zero : s.reg 15=.nil) :
    ∃ u t ts, joinDescent.Runs s u ((joinVisit.cost+2)*(l.depth+r.depth+1)+1) s.size ∧ JoinedPath s u l r fs t ts := by
  by_cases nilL : l=.nil
  · subst l
    let m := (s.put 0 (s.reg 8)).put 12 (.scalar 1)
    have run : joinVisit.exec s=some m := by simp [joinVisit,emptyLeft,ops,Script.exec,Atom.exec,Assignment.eval,
      Comparison.target,zip.left.ptr,root,zero,m]
    apply join_end run flag zero (by rfl) zero
    refine ⟨⟨zip.ptr,zip.right,zip.separate,zip.left.stack,zip.stack⟩,
      by rw [RBNode.append.eq_def],Nat.le_add_right ..,by simp [names],fun _ _ => rfl,?_,rfl⟩
    intro j hj _ _ n12
    have n0 : j≠0 := by intro e;subst j;contradiction
    simp [m,Store.put,n0,n12]
  by_cases nilR : r=.nil
  · subst r
    let m := s.put 12 (.scalar 1)
    have np : s.reg 0≠.nil := zip.left.ptr ▸ root_live nilL
    have rp : s.reg 8=.nil := zip.ptr
    have run : joinVisit.exec s=some m := by
      simp [joinVisit,finishSearch,Merger.Physical.BridgeCode.set,assign,Script.exec,Atom.exec,Assignment.eval,
        Comparison.target,np,rp,zero,m]
    apply join_end run flag zero (by rfl) zero
    have val : l.append .nil=l := by cases l <;> rw [RBNode.append.eq_def]
    exact ⟨⟨zip.left.ptr,zip.left.stored,zip.left.separate,zip.left.stack,zip.left.disjoint⟩,congrArg (joinRecover fs) val.symm,
      Nat.le_add_right ..,by simp [names],fun _ _ => rfl,fun j _ _ _ n => Function.update_of_ne n ..,rfl⟩
  obtain ⟨a,b,f,move⟩ := move_exists nilL nilR
  obtain ⟨m,ev,next,kept,reg⟩ := advance_exec move zip zero
  have visit : joinVisit.exec s=some m := by simp [joinVisit,Script.exec,Comparison.target,zip.left.ptr,zip.ptr,
    root_live nilL,root_live nilR,zero,ev]
  obtain ⟨u,t,ts,run,post⟩ := joinDescent_runs m a b (f::fs) next
    ((reg 12 (by decide) (by decide) (by decide)).trans flag) ((reg 15 (by decide) (by decide) (by decide)).trans zero)
  obtain ⟨body,size⟩ := joinVisit.sound 0 visit
  have go : descentTest.target s=some true := by simp [descentTest,Comparison.target,flag,zero]
  have walk := Routine.while_step go body run
  have dep := move.depth
  have bound := Nat.mul_le_mul_left (joinVisit.cost+2) dep
  refine ⟨u,t,ts,walk.mono (by rw [Nat.mul_succ (joinVisit.cost+2) (l.depth+r.depth)];omega) (by simp [size]),
    ⟨post.zipper,post.value.trans (congrArg (joinRecover fs) move.append),?_,?_,?_,?_,post.size.trans size⟩⟩
  · have more := post.count;rw [List.length_cons] at more;omega
  · rw [post.own]
    change stackNames (f.crumbs++encoded fs)∪names a∪names b=_
    rw [stack_append]
    calc
      _ = stackNames (encoded fs) ∪ (stackNames f.crumbs∪names a∪names b) := by ac_rfl
      _ = _ := by rw [move.owned];ac_rfl
  · apply kept.compose post.outside (Finset.Subset.refl _)
    rw [←move.owned]
    intro i hi;simp only [Finset.mem_union] at hi ⊢;tauto
  · intro j hj n8 n9 n12
    exact (post.saved _ hj n8 n9 n12).trans (reg _ hj n8 n9)
termination_by l.depth+r.depth
decreasing_by exact Nat.lt_of_succ_le move.depth

def startJoin : Code := ops [.assignment (.clear 4),.assignment (.clear 12),.assignment (.clear 15)]
def splice : Routine 16 4 := .seq 0 (startJoin.code 0) (.seq 0 joinDescent joinReturn)
def spliceRate := startJoin.cost+joinVisit.cost+joinBody.cost+(mark 4).cost+12

/-- The two roots are in registers zero and eight. The caller can keep
other state co-resident in the heap, and registers thirteen and fourteen
survive both loops. -/
theorem splice_runs (s : Mem) (l r : Tree) (left : Stored s.heap l) (right : Stored s.heap r)
    (ls : Separate l) (rs : Separate r) (sep : Disjoint (names l) (names r))
    (lp : s.reg 0=root l) (rp : s.reg 8=root r) :
    ∃ u, splice.Runs s u (spliceRate*(l.depth+r.depth+1)) s.size ∧
      u.reg 0=root (l.append r) ∧ Stored u.heap (l.append r) ∧ Separate (l.append r) ∧
      Outside s.heap u.heap (names l∪names r) ∧ u.reg 13=s.reg 13 ∧ u.reg 14=s.reg 14 ∧ u.reg 15=.nil := by
  let m := ((s.put 4 .nil).put 12 .nil).put 15 .nil
  have init : startJoin.exec s=some m := rfl
  have bounds : Two m l r (encoded []) :=
    ⟨⟨lp,left,ls,.nil,by simp [encoded,stackNames]⟩,rp,right,rs,sep,by simp [encoded,stackNames]⟩
  obtain ⟨b,t,ts,desc,post⟩ := joinDescent_runs m l r [] bounds rfl rfl
  obtain ⟨u,asc,zip,frame,save⟩ := joinReturn_runs b t ts post.zipper
  have val : joinRecover ts t=l.append r := post.value
  have owned : stackNames (encoded ts)∪names t=names l∪names r := by simpa [encoded,stackNames] using post.own
  have size : b.size=s.size := post.size
  have cap : ts.length≤l.depth+r.depth := by simpa using post.count
  have count := Nat.mul_le_mul_left (joinBody.cost+2) cap
  refine ⟨u,?_,val ▸ zip.ptr,val ▸ zip.stored,val ▸ zip.separate,post.outside.compose frame (Finset.Subset.refl _) owned.le,
    (save 13 (by decide) (by decide) (by decide) (by decide)).trans (post.saved 13 (by decide) (by decide) (by decide) (by decide)),
    (save 14 (by decide) (by decide) (by decide) (by decide)).trans (post.saved 14 (by decide) (by decide) (by decide) (by decide)),
    (save 15 (by decide) (by decide) (by decide) (by decide)).trans (post.saved 15 (by decide) (by decide) (by decide) (by decide))⟩
  have run := Routine.seq_runs 0 (startJoin.sound 0 init).1 (Routine.seq_runs 0 desc asc)
  apply run.mono
  · unfold spliceRate
    rw [Nat.mul_succ (startJoin.cost+joinVisit.cost+joinBody.cost+(mark 4).cost+12),
      Nat.mul_succ (joinVisit.cost+2)]
    nlinarith [Nat.zero_le ((startJoin.cost+(mark 4).cost+8)*(l.depth+r.depth))]
  · change max s.size (max s.size b.size) ≤ s.size
    simp [size]

end DCH.Columns.TreeMachine
