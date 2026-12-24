module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowRead
import Mathlib.Tactic

/-! Both boundary projections use the same array and the same pair of working guard records. Operand loading and interpolation are charged at their compiled instruction costs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def edgesInput : Code :=
  .seq (assign (.copy 173 146)) <| .seq (load 146 6 147) <|
  .seq (assign (.copy 174 149)) (load 149 1 148)

def saveTriple : Code :=
  .seq (assign (.copy 159 143)) <| .seq (assign (.copy 160 144)) (assign (.copy 161 145))

def align : Code := .seq edgesInput <| .seq (projectAt 146 147 60) <| .seq saveTriple (projectAt 148 149 61)

theorem edges_input (s : Mem) {L} {a : ColumnArray L} {lo hi} (edges : Edges s a lo hi) :
    ∃t,edgesInput.exec s=some t ∧ t.heap=s.heap ∧ t.reg 146=.ptr edges.i ∧ t.reg 147=.ptr edges.j ∧
      t.reg 148=.ptr edges.u ∧ t.reg 149=.ptr edges.v ∧ ∀i : Reg,i.val<146 → t.reg i=s.reg i := by
  let z := s.put 146 (.ptr edges.i)
  let y := z.put 147 (.ptr edges.j)
  let x := y.put 149 (.ptr edges.v)
  let t := x.put 148 (.ptr edges.u)
  have one : (assign (.copy 173 146) : Code).exec s=some z := by
    change some (s.put 146 (s.reg 173))=_;rw [edges.left]
  have two : (load 146 6 147 : Code).exec z=some y := read_exec (by simp [z,Store.put]) edges.next
  have three : (assign (.copy 174 149) : Code).exec y=some x := by
    change some (y.put 149 (s.reg 174))=_;rw [edges.right]
  have four : (load 149 1 148 : Code).exec x=some t := read_exec (by simp [x,Store.put]) edges.prev
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp only [edgesInput,Script.exec,one,two,three,four,Option.bind_some]
  intro i low
  have diff (j : Reg) (hi : 146≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [t,z,y,x,Store.put,diff 146 (by decide),diff 147 (by decide),diff 148 (by decide),diff 149 (by decide)]

theorem save_triple (s : Mem) {p} (out : Output s p 159 160 161) :
    ∃t,saveTriple.exec s=some t ∧ t.heap=s.heap ∧ Nonempty (Output t p 143 144 145) ∧
      ∀i : Reg,i∉[143,144,145] → t.reg i=s.reg i := by
  let t := ((s.put 143 (s.reg 159)).put 144 (s.reg 160)).put 145 (s.reg 161)
  refine ⟨t,rfl,rfl,⟨⟨out.values,out.correct,out.x,out.y,out.scale⟩⟩,?_⟩
  intro i m
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  simp [t,Store.put,m]

theorem align_runs (s : Mem) {L} {a : ColumnArray L} {lo hi : Point} (edges : Edges s a lo.1 hi.1)
    {i j} (first : s.reg 60=.ptr i) (last : s.reg 61=.ptr j)
    (left : Column s.heap i lo) (right : Column s.heap j hi) :
    ∃t,(align.code 5).Runs s t 250 s.size ∧ t.heap=s.heap ∧
      Nonempty (Output t (a.vertical lo.1) 143 144 145) ∧ Nonempty (Output t (a.vertical hi.1) 159 160 161) ∧
      t.reg 146=.ptr edges.i ∧ t.reg 147=.ptr edges.j ∧ t.reg 148=.ptr edges.u ∧ t.reg 149=.ptr edges.v ∧
      ∀i : Reg,i.val<143 → t.reg i=s.reg i := by
  obtain ⟨u,init,hu,pi,pj,pu,pv,ku⟩ := edges_input s edges
  obtain ⟨v,low,hv,⟨left_⟩,kv⟩ := project_at u 146 147 60 pi pj ((ku _ (by decide)).trans first)
    (hu ▸ edges.first) (hu ▸ left) (by decide) (by decide) (by decide)
  obtain ⟨w,save,hw,⟨held⟩,kw⟩ := save_triple v left_
  have keep (i : Reg) (bound : i.val<150) (m : i∉[143,144,145]) := (kw i m).trans (kv _ bound)
  have heap := hw.trans (hv.trans hu)
  obtain ⟨t,high,ht,right_,kt⟩ := project_at w 148 149 61
    ((keep _ (by decide) (by decide)).trans pu) ((keep _ (by decide) (by decide)).trans pv)
    ((keep _ (by decide) (by decide)).trans ((ku _ (by decide)).trans last))
    (heap ▸ edges.last) (heap ▸ right) (by decide) (by decide) (by decide)
  have both : align.exec s=some t := by simp only [align,Script.exec,init,low,save,high,Option.bind_some]
  have pinned (i : Reg) (bound : i.val<150) (m : i∉[143,144,145]) := (kt i bound).trans (keep i bound m)
  refine ⟨t,(align.sound 5 both).1.mono (by decide) le_rfl,ht.trans heap,
    ⟨⟨held.values,held.correct,(kt _ (by decide)).trans held.x,(kt _ (by decide)).trans held.y,
      (kt _ (by decide)).trans held.scale⟩⟩,right_,
    (pinned _ (by decide) (by decide)).trans pi,(pinned _ (by decide) (by decide)).trans pj,
    (pinned _ (by decide) (by decide)).trans pu,(pinned _ (by decide) (by decide)).trans pv,?_⟩
  intro i h
  have diff (j : Reg) (hi : 143≤j.val) : i≠j := fun e => (h.trans_le hi).ne (congrArg Fin.val e)
  exact (pinned i (by omega) (by simp [diff 143 (by decide),diff 144 (by decide),diff 145 (by decide)])).trans
    (ku i (by omega))

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
