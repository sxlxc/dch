module

public import DCH.Merger.Machine.BridgeCrossingInstall

/-! Filter a finite certificate by the actual splice guards. Its column
is stored as a numerator and positive denominator. The machine compares
cross products and keeps the source references available for FindBridge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CrossingRoute
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay Set
open scoped Classical

def keep (upper : Bool) (x : ℝ) (g : Option Cell) :=
  ∀ c∈g,if upper then ¬c.point.1<x else c.point.1<x

def check (upper : Bool) (g : Reg) : Code :=
  .branch (.equal g 5) .skip <|
    .seq (getX g 31) <| .seq (assign (.arithmetic .mul 31 32 31)) <|
      .branch (.less 31 30) (if upper then assign (.clear 18) else .skip)
        (if upper then .skip else assign (.clear 18))

def gate : Code := .seq (load 36 0 30) <| .seq (load 36 7 32) <|
  .seq (assign (.copy 36 18)) <| .seq (check false 1) (check true 3)

private theorem check_exec (s : Mem) (upper : Bool) (g : Reg) (guard : Option Cell) (x den : ℝ)
    (pos : 0<den) (cur : s.reg g=word guard) (num : s.reg 30=.scalar (x*den)) (scale : s.reg 32=.scalar den)
    (nul : s.reg 5=.nil) (live : ∀ c∈guard,HasPayload s.heap c) :
    ∃ t,(check upper g).exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if keep upper x guard then s.reg 18 else .nil) ∧
      ∀ k : Reg,k≠18 → k≠31 → t.reg k=s.reg k := by
  cases guard with
  | none => exact ⟨s,by simp [check,Script.exec,Comparison.target,cur,word,nul],rfl,by simp [keep],fun _ _ _ => rfl⟩
  | some c =>
    let v := (s.put 31 (.ptr c.base)).put 31 (.scalar c.point.1)
    let w := v.put 31 (.scalar (c.point.1*den))
    have read_ : (getX g 31).exec s=some v := getX_exec (live c rfl) cur
    have mult : (assign (.arithmetic .mul 31 32 31) : Code).exec v=some w := by
      simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,v,w,Store.put,scale]
    have flag : (Comparison.less 31 30).target w=some (decide (c.point.1<x)) := by
      simp [Comparison.target,w,v,Store.put,num,pos]
    have frame (k : Reg) (ne : k≠31) : w.reg k=s.reg k := by simp [w,v,Store.put,ne]
    by_cases yes : keep upper x (some c)
    · refine ⟨w,?_,rfl,by rw [ite_eq_left yes];exact frame _ (by decide),fun k _ ne => frame k ne⟩
      cases upper <;> simp_all [check,keep,Script.exec,Comparison.target,word]
    · refine ⟨w.put 18 .nil,?_,rfl,by simp [yes,Store.put],fun k a b => (Function.update_of_ne a ..).trans (frame k b)⟩
      cases upper <;> simp_all [check,keep,Script.exec,Comparison.target,word,assign,Atom.exec,Assignment.eval]

theorem gate_exec (s : Mem) (p : Proposal) (x : ℝ) (lo hi : Option Cell) (col : Column s.heap (p.row,x))
    (row : s.reg 36=.ptr p.row) (left : s.reg 1=word lo) (right : s.reg 3=word hi) (nul : s.reg 5=.nil)
    (lv : ∀ c∈lo,HasPayload s.heap c) (rv : ∀ c∈hi,HasPayload s.heap c) :
    ∃ t,gate.exec s=some t ∧ t.heap=s.heap ∧
      t.reg 18=(if activeTag (lo.map Cell.point) (hi.map Cell.point) (tagAt p x) then .ptr p.row else .nil) ∧
      ∀ k : Reg,k≠18 → k≠30 → k≠31 → k≠32 → t.reg k=s.reg k := by
  obtain ⟨d,pos,num,den⟩ := col
  let a := s.put 30 (.scalar (x*d))
  let b := a.put 32 (.scalar d)
  let c := b.put 18 (.ptr p.row)
  have n : (load 36 0 30).exec s=some a := read_exec row num
  have scale : (load 36 7 32).exec a=some b := read_exec (s:=a) row den
  have init : (assign (.copy 36 18) : Code).exec b=some c := by simp [b,a,c,assign,Atom.exec,Assignment.eval,Script.exec,Store.put,row]
  have frame (k : Reg) (h : k≠18) (i : k≠30) (j : k≠32) : c.reg k=s.reg k := by simp [c,b,a,Store.put,h,i,j]
  obtain ⟨u,test,uh,flag,uk⟩ := check_exec c false 1 lo x d pos left rfl rfl nul lv
  obtain ⟨t,test',th,flag',tk⟩ := check_exec u true 3 hi x d pos ((uk 3 (by decide) (by decide)).trans right)
    (uk 30 (by decide) (by decide)) (uk 32 (by decide) (by decide)) ((uk 5 (by decide) (by decide)).trans nul) (uh ▸ rv)
  refine ⟨t,by simp [gate,Script.exec,n,scale,init,test,test'],th.trans uh,?_,
    fun k h i j l => (tk k h j).trans ((uk k h j).trans (frame k h i l))⟩
  have active : activeTag (lo.map Cell.point) (hi.map Cell.point) (tagAt p x) ↔ keep false x lo ∧ keep true x hi := by
    simp [activeTag,afterGuard,tagAt,CertificateEventDelta.finiteTag,keep]
  rw [flag',flag,if_congr active rfl rfl]
  by_cases yes : keep false x lo <;> by_cases ok : keep true x hi <;> simp [yes,ok,c,Store.put]

end DCH.Merger.Physical.BridgeCode.CrossingRoute
