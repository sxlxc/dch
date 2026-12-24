module

public import DCH.Merger.Machine.BridgeRayCachedEdge

/-! Read the two shells and the tip of a positioned endpoint finger.
Open-span comparisons and the orientation determinant decide its ray
in constant native time, in either traversal direction. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def comparePair : Code := .seq (getX 22 31) <| .seq (getX 36 30) <| .seq (getX 23 32) <|
  .branch (.less 31 30) (.branch (.less 30 32) test clearFlag) clearFlag

def compared (a b c : Cell) := if a.point.1<c.point.1 ∧ c.point.1<b.point.1 ∧ above a b c then some (a,b) else none
def compareSafe (k : Reg) := triSafe k ∧ k≠31 ∧ k≠32
def probeSafe (k : Reg) := compareSafe k ∧ k≠22 ∧ k≠23

theorem compare_exec (s : Mem) (a b c : Cell) (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr)
    (pc : s.reg 36=.ptr c.addr) (av : HasPayload s.heap a) (bv : HasPayload s.heap b) (cv : HasPayload s.heap c)
    (zero : s.reg 19=.scalar 0) :
    ∃ t,comparePair.exec s=some t ∧ t.heap=s.heap ∧ Ports t (compared a b c) ∧ ∀ k,compareSafe k → t.reg k=s.reg k := by
  let u := (s.put 31 (.ptr a.base)).put 31 (.scalar a.point.1)
  let v := (u.put 30 (.ptr c.base)).put 30 (.scalar c.point.1)
  let w := (v.put 32 (.ptr b.base)).put 32 (.scalar b.point.1)
  have loadA : (getX 22 31).exec s=some u := getX_exec av pa
  have loadC : (getX 36 30).exec u=some v := getX_exec cv pc
  have loadB : (getX 23 32).exec v=some w := getX_exec bv pb
  have left : (Comparison.less 31 30).target w=some (decide (a.point.1<c.point.1)) := rfl
  have right : (Comparison.less 30 32).target w=some (decide (c.point.1<b.point.1)) := rfl
  have held (k) (ok : compareSafe k) : w.reg k=s.reg k := by
    have n30 : k≠30 := fun eq => ok.1.2 (by simp [eq])
    simp [w,v,u,Store.put,ok.2.1,ok.2.2,n30]
  by_cases pass : a.point.1<c.point.1 ∧ c.point.1<b.point.1
  · obtain ⟨t,act,mem,flag,regs⟩ := test_exec w a b c pa pb pc av bv cv zero
    refine ⟨t,by simp only [comparePair,Script.exec,loadA,Option.bind_some,loadC,loadB,left,right,decide_eq_true pass.1,decide_eq_true pass.2,ite_true,act],mem,?_,
      fun k h => (regs k h.1).trans (held k h)⟩
    by_cases up : above a b c
    · simp only [compared,pass.1,pass.2,up,and_self,ite_true,Ports,Option.map_some,word,Option.getD_some,Option.some.injEq,Prod.mk.injEq]
      exact ⟨by simpa [up] using flag,fun p q eq => eq.1 ▸ eq.2 ▸
        ⟨(regs 22 (by unfold triSafe;decide)).trans pa,(regs 23 (by unfold triSafe;decide)).trans pb⟩⟩
    · simpa [compared,pass,up,Ports,word] using flag
  · let t := w.put 18 .nil
    have clear : clearFlag.exec w=some t := rfl
    refine ⟨t,?_,rfl,?_,fun k h => (Function.update_of_ne (fun eq => h.1.2 (by simp [eq])) ..).trans (held k h)⟩
    · by_cases low : a.point.1<c.point.1
      · have high := not_and.mp pass low
        simp only [comparePair,Script.exec,loadA,Option.bind_some,loadC,loadB,left,right,decide_eq_true low,decide_eq_false high,ite_true,Bool.false_eq_true,ite_false,clear]
      · simp only [comparePair,Script.exec,loadA,Option.bind_some,loadC,loadB,left,decide_eq_false low,Bool.false_eq_true,ite_false,clear]
    · have no : ¬(a.point.1<c.point.1 ∧ c.point.1<b.point.1 ∧ above a b c) := fun h => pass ⟨h.1,h.2.1⟩
      simp [compared,no,Ports,word,t,Store.put]

def orderPair (left : Bool) : Code := if left then .skip else exchange 22 23
def cachedProbe (left : Bool) : Code := .branch (.equal 23 5) clearFlag (.seq (orderPair left) comparePair)

private theorem order_pair (left : Bool) (s : Mem) (a b : Cell) (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr) :
    ∃ t,(orderPair left).exec s=some t ∧ t.heap=s.heap ∧ t.reg 22=.ptr (if left then a else b).addr ∧
      t.reg 23=.ptr (if left then b else a).addr ∧ ∀ k,probeSafe k → t.reg k=s.reg k := by
  cases left
  · let t := exchanged s 22 23
    refine ⟨t,?_,rfl,by simp [t,exchanged,Store.put,pb],by simp [t,exchanged,Store.put,pa],?_⟩
    · simp [orderPair,exchange,exchanged,Script.exec,assign,Atom.exec,Assignment.eval,t,Store.put,Function.update]
    · intro k h
      have low := h.1.1.1
      have ne : k≠44 := by intro e;subst k;contradiction
      simp [t,exchanged,Store.put,h.2.1,h.2.2,ne]
  · exact ⟨s,rfl,rfl,pa,pb,fun _ _ => rfl⟩

private theorem short (s : Mem) (left : Bool) (nil_ : s.reg 5=.nil) (empty : s.reg 23=.nil) :
    ∃ t,(cachedProbe left).exec s=some t ∧ t.heap=s.heap ∧ Ports t none ∧ ∀ k,probeSafe k → t.reg k=s.reg k := by
  let t := s.put 18 .nil
  exact ⟨t,by simp [cachedProbe,Script.exec,Comparison.target,empty,nil_,clearFlag,assign,Atom.exec,Assignment.eval,t],rfl,
    ⟨rfl,by simp⟩,fun k h => Function.update_of_ne (fun eq => h.1.1.2 (by simp [eq])) ..⟩

theorem cached_probe_exec (s : Mem) (left : Bool) (xs : List Cell) (tip : Option Cell)
    (order : xs.Pairwise (fun a b => a.point.1<b.point.1))
    (rows : ∀ a∈xs,HasPayload s.heap a) (data : ∀ c∈tip,HasPayload s.heap c)
    (cur : positioned s (atTip (oriented left xs) left tip)) (pt : s.reg 36=word tip)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t,(cachedProbe left).exec s=some t ∧ t.heap=s.heap ∧ Ports t (tip.bind (found xs)) ∧
      ∀ k,probeSafe k → t.reg k=s.reg k := by
  cases tip with
  | none => exact short s left nil_ cur.2
  | some c =>
    let front := frontier left (axis left c.point) (oriented left xs)
    have edge : nearPair left c.point.1 front=bracket c.point.1 xs := cached_edge left c.point.1 xs order
    change positioned s front at cur
    change ∃ _,_ ∧ _ ∧ Ports _ (found xs c) ∧ _
    rw [found,←edge]
    have sub : front.Sublist (oriented left xs) := frontier_sublist ..
    match ef : front with
    | [] | [_] =>
      obtain ⟨t,act,mem,r,held⟩ := short s left nil_ cur.2
      exact ⟨t,act,mem,r,held⟩
    | a::b::bs =>
      have pa : s.reg 22=.ptr a.addr := cur.1
      have pb : s.reg 23=.ptr b.addr := cur.2
      obtain ⟨w,route,mem,lo,hi,regs⟩ := order_pair left s a b pa pb
      have item (q : Cell) (m : q∈a::b::bs) : HasPayload w.heap q := by
        apply mem ▸ rows q
        have o := sub.subset m;cases left;exact List.mem_reverse.mp o;exact o
      have pA : HasPayload w.heap (if left then a else b) := by cases left;exact item b (by simp);exact item a (by simp)
      have pB : HasPayload w.heap (if left then b else a) := by cases left;exact item a (by simp);exact item b (by simp)
      obtain ⟨t,call,heap,report_,held⟩ := compare_exec w _ _ c lo hi ((regs 36 (by unfold probeSafe compareSafe triSafe;decide)).trans pt)
        pA pB (mem ▸ data c rfl) ((regs 19 (by unfold probeSafe compareSafe triSafe;decide)).trans zero)
      have go : (Comparison.equal 23 5).target s=some false := by simp [Comparison.target,pb,nil_]
      refine ⟨t,by simp [cachedProbe,Script.exec,go,route,call],heap.trans mem,?_,fun k h => (held k h.1).trans (regs k h)⟩
      cases left <;> simp only [nearPair,Bool.false_eq_true,ite_false,ite_true,compared] at report_ ⊢ <;>
        split_ifs at report_ ⊢ <;> simp_all [Option.filter_some]

end DCH.Merger.Physical.BridgeCode.RayScan
