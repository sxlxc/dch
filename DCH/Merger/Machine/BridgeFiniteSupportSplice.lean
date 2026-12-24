module

public import DCH.Merger.Machine.BridgeFiniteSupportGeometry

/-! Run the source walk on the actual post-splice thread. The machine resets
a removed starting shell using a retained guard or the source header. The
bound is in the length of the replacement packet on either oriented chain. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan CertificateDifference
open scoped Classical

def prepareColumn : Code := .seq (load 36 0 30) <| .seq (load 36 7 32) (set 37 1)
def findEdited (d forward : Bool) : Routine R F := .seq 5 ((chooseStart d forward).code 5) (search forward)
def editedCost (d forward : Bool) (n : ℕ) := (chooseStart d forward).cost+1+(prepareColumn.cost+1+work forward n)

private theorem before_iff (f : Bool) (q : Row) (c : Cell) :
    before f q.2 c ↔ axis f c.point<(if f then q.2 else -q.2) := by cases f <;> simp [axis,before]

theorem edited (d f : Bool) (s : Mem) (r : ℕ) (xs pre packet post : List Cell)
    (pivot anchor past lo hi : Cell) (oa ob na nb : List Cell) (q : Row)
    (orient : oriented f xs=pre++packet++post)
    (old : pre++pivot::post=oa++anchor::past::ob) (new_ : pre++packet++post=na++lo::hi::nb)
    (ord : (pre++pivot::post).Pairwise (fun a b => axis f a.point<axis f b.point))
    (ord' : (oriented f xs).Pairwise (fun a b => axis f a.point<axis f b.point))
    (oldIn : before f q.2 anchor ∧ before (!f) q.2 past) (newIn : before f q.2 lo ∧ before (!f) q.2 hi)
    (distinct : anchor.addr=pivot.addr → anchor=pivot)
    (thread : Thread s.heap r xs) (cur : s.reg 22=.ptr anchor.addr) (root : s.reg (header d)=.ptr r)
    (removed : s.reg 6=.ptr pivot.addr) (guard_ : s.reg (predReg f)=word pre.getLast?)
    (col : Column s.heap q) (event : s.reg 36=.ptr q.1) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,(findEdited d f).Runs s t (editedCost d f packet.length) s.size ∧ t.heap=s.heap ∧
      t.reg 22=.ptr lo.addr ∧ t.reg 23=.ptr hi.addr ∧
      ∀k : Reg,k∉[22,23,30,31,32,37] → t.reg k=s.reg k := by
  let column := if f then q.2 else -q.2
  have reverse_ (c : Cell) (early : before (!f) q.2 c) : column<axis f c.point := by
    cases f <;> simpa [before,axis,column] using early
  obtain ⟨discard,visit,cut,start_,nz,len⟩ := short_window (fun c : Cell => axis f c.point) column
    pre packet post pivot anchor past lo hi oa ob na nb old new_ ord (orient ▸ ord')
    ⟨(before_iff ..).mp oldIn.1,reverse_ _ oldIn.2⟩ ⟨(before_iff ..).mp newIn.1,reverse_ _ newIn.2⟩
  have last_ : visit.getLast?=some lo := by simpa [List.getLast?_append_of_ne_nil _ nz] using (congrArg List.getLast? cut.symm)
  obtain ⟨trail,shape⟩ := List.getLast?_eq_some_iff.mp last_
  have src : oriented f xs=discard++(trail++[lo])++hi::nb := by
    calc
      _=na++lo::hi::nb := orient.trans new_
      _=(na++[lo])++hi::nb := by simp
      _=_ := by rw [cut,shape]
  obtain ⟨u,begin_,heap,where_,keep⟩ := choose_run d f s (some anchor) pre.getLast? pivot xs r cur removed guard_ nul root thread
  have reset : restart (some anchor) pivot pre.getLast? (tipOf xs f)=start anchor pivot pre (pre++packet++post) := by
    rw [←orient,←oriented_tip f xs]
    by_cases eq : anchor=pivot
    · simp [restart,start,eq]
    · have no : anchor.addr≠pivot.addr := fun h => eq (distinct h)
      simp [restart,start,eq,no]
  have ready : u.reg 22=nextAt ((trail++[lo]).map Cell.addr) .nil := by
    rw [where_,reset,←start_,shape]
    cases trail <;> rfl
  obtain ⟨chain,payload⟩ := oriented_rows thread f
  rw [src,List.map_append,links_append,List.map_append,links_append] at chain
  have links : Links u.heap (link f) ((trail++[lo]).map Cell.addr) (.ptr hi.addr) := heap ▸ chain.1.2
  have live (c) (m : c∈trail++[lo,hi]) : HasPayload u.heap c := by
    apply heap ▸ payload c
    rw [src]
    have m' : c∈(trail++[lo])++hi::nb := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using List.mem_append_left nb m
    simpa only [List.append_assoc] using List.mem_append_right discard m'
  have before_ (c) (m : c∈trail++[lo]) : before f q.2 c := by
    have h : c∈na++[lo] := cut ▸ List.mem_append_right discard (shape ▸ m)
    rcases List.mem_append.mp h with mem|end_
    · exact (before_iff ..).mpr (((List.pairwise_append.mp ((orient.trans new_) ▸ ord')).2.2 c mem lo List.mem_cons_self).trans ((before_iff ..).mp newIn.1))
    · exact (List.mem_singleton.mp end_) ▸ newIn.1
  have stop : ¬before f q.2 hi := fun wrong => ((before_iff ..).mp wrong).asymm (reverse_ hi newIn.2)
  obtain ⟨t,call,out,lo_,hi_,regs⟩ := run f u trail lo hi q links ready live before_ stop (heap ▸ col)
    ((keep 36 (by decide)).trans event) ((keep 19 (by decide)).trans zero)
  have count : trail.length≤packet.length := by simpa [shape] using len
  have costs := Nat.mul_le_mul_left ((step f).cost+2) (Nat.add_le_add_right count 1)
  have full := Routine.seq_runs 5 (Script.sound _ 5 begin_).1 call
  refine ⟨t,full.mono (by unfold editedCost work prepareColumn at *;omega) (by simp [Store.size,heap]),out.trans heap,lo_,hi_,?_⟩
  intro k m
  exact (regs k m).trans (keep k (fun h => m (by simp [h])))

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
