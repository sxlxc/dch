module
public import DCH.Unified.Merger.SplitterFast.Cut
public import DCH.Unified.Merger.SplitterFast.Answer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

open FingerTree24SplitJoin (splitAtRoutine splitAtLogRoutine_runs C_sp)

def splitCode := seq cutCode copyRight

variable {s : Mem} {xs pre suf : List Item} {m : Item} {p i : ℕ} {a f : Rows}

theorem cut_runs (o : Ready s (pre ++ m::suf) p a f) (r : pivot s m)
    (pt : s.reg 1 = .ptr m.addr)
    (flag : s.reg 29 = .scalar 1) :
    ∃ t w l b q z, Run cutCode s t w (f.keys.card+2*(pre.length+(m::suf).length)+2) ∧
      Pair t pre (m::suf) q z l b f ∧ pivot t m ∧ t.reg 29 = .scalar 1 ∧
      w+scale*(q+z) ≤ scale*p+C_split*(1+Nat.log 2 (min pre.length (m::suf).length+1))+67 := by
  obtain ⟨root,_,_,rt,_,_,tree,_⟩ := o.tree (by simp)
  obtain ⟨u,run,heap,rr,ip,ready⟩ := cut_init o r pt flag
  obtain ⟨v,l,b,q,z,k,go,h,d,df,left,right,fee,_⟩ := splitAtLogRoutine_runs
    (s:=u.base (R:=28) (K:=4)) tree (heap.trans o.heap) o.disj (rr.trans rt) ip
  have br := splitAtRoutine.bank_runs (u.extra (R:=28) (K:=4)) go
  rw [Store.extend_base] at br
  have mid := protect_runs cutPorts (by decide) br
  obtain ⟨t,fin,pair,piv,fl⟩ := cut_end (v:=v.extend (u.extra (R:=28) (K:=4))) ready h d df left right
  have sz := o.size_le
  rw [List.length_append] at sz
  have bound := Full.Run.output mid
  change k+scale*(q+z) ≤ scale*p+_ at fee
  refine ⟨t,_,l,b,q,z,((lifted run).seq (mid.seq (lifted fin))).mono le_rfl ?_,pair,piv,fl,?_⟩
  · unfold C_sp at *;omega
  · rw [show cutPorts.length = 10 from rfl];omega


def finishSingle := seq (liftCode (pivotStep.toRoutine 27)) splitCode
def cutFee := insertFee + 120 + splitAllowance

theorem split_runs {es : Entries} {c : ProtectedColoring es.length} {moves : ℕ}
    {closed : SplitterIO.ClosedRep} (o : Ready s xs p a f) (eq : values xs = es)
    (hit : c.Uncolored i) (pt : s.reg 21 = ptr xs i)
    (hm : moves ≤ 2*(min (i-1) (xs.length-(i-1))).log2+8) :
    ∃ t z w, Run finishSingle s t w (f.keys.card+2*xs.length+3) ∧
      Answer closed es c t f z ∧ w+z ≤ closedSinglePhi xs.length p moves+cutFee := by
  subst es
  obtain ⟨lo,hi⟩ := hit.real
  rw [values,List.length_map] at hi
  have lt : i-1 < xs.length := by omega
  let m := xs[i-1]
  have addr : s.reg 21 = .ptr m.addr := pt.trans (ptr_item lo hi)
  obtain ⟨row,lk,key,pay⟩ := o.lookup (List.getElem_mem lt)
  let u := (((s.put 1 (.ptr m.addr)).put 2 (.scalar m.key)).put 3 m.payload).put 29 (.scalar 1)
  have read : (pivotStep.toRoutine 27).Runs s u 7 s.size := by
    refine (Step.sound _ _ ?_).1
    change s.heap.lookup m.addr = _ at lk
    simp +decide [pivotStep,Step.seqList,Step.exec,addr,lk,key,pay,u,Store.put,m]
  have r : Ready u xs p a f := by
    refine ⟨?_,o.heap,o.disj,?_,?_,?_,?_⟩ <;> simp +decide [u,Store.put,o.shape,o.left,o.right,o.null,o.unit]
  let pre := xs.take (i-1)
  let suf := xs.drop i
  have tail : xs.drop (i-1) = m::suf := by rw [List.drop_eq_getElem_cons lt,Nat.sub_add_cancel lo]
  have split : xs = pre ++ m :: suf := by rw [←tail,List.take_append_drop]
  have take : xs.take i = pre ++ [m] := by
    simpa only [Nat.sub_add_cancel lo] using List.take_succ_eq_append_getElem lt
  have len : pre.length = i-1 := by simp [pre,min_eq_left lt.le]
  have len' : (m::suf).length = xs.length-(i-1) := by rw [←tail,List.length_drop]
  have total : xs.length = pre.length+(m::suf).length := by omega
  obtain ⟨v,k,l,b,q,j,run,pair,piv,fl,fee⟩ := cut_runs (pre:=pre) (m:=m) (suf:=suf)
    (show Ready u (pre ++ m::suf) p a f by rw [←split];exact r)
    (by simp +decide [pivot,u,Store.put]) (by simp +decide [u,Store.put]) (by simp [u,Store.put])
  have ord := o.sorted
  rw [split,List.map_append,List.pairwise_append] at ord
  have less : ∀ x ∈ pre, x.key < m.key := fun x hx =>
    ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
  obtain ⟨t,z,w,go,out,cost⟩ := copyRight_runs pair piv fl less
  have sz := o.size_le
  have bank := split_credit pre.length (m::suf).length moves (by rw [len,len'];exact hm)
  refine ⟨t,_,_,((lifted read).seq (run.seq go)).mono le_rfl (by omega),
    .inr ⟨i,m,hit,?_,z,?_,rfl⟩,?_⟩
  · rw [values,List.getElem?_map,List.getElem?_eq_getElem lt];rfl
  · unfold values at *
    rw [←List.map_take,←List.map_drop,take,tail,List.map_append];exact out
  · rw [values,←List.map_take,←List.map_drop,take,tail,List.length_map,List.length_map,
      List.length_append,List.length_singleton,closedSinglePhi,cutFee,total]
    omega
