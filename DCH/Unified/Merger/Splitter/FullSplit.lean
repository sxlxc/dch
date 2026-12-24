module
public import DCH.Unified.Merger.Splitter.FullCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

open FingerTree24SplitJoin (splitAtRoutine splitAtLogRoutine_runs C_sp)

def splitCode := seq cutCode copyRight
def splitFund (n : ℕ) := C_split*(n+2)

variable {s : Mem} {xs pre suf : List Item} {m : Item} {p i : ℕ} {a f : Rows}

theorem cut_runs (o : OpenTreeRep s (pre ++ m::suf) p a f) (r : pivot s m)
    (pt : s.reg 1 = .ptr m.addr) (rank : s.reg 15 = num (pre.length+1))
    (flag : s.reg 29 = .scalar 1) :
    ∃ t w l b q z, Run cutCode s t w (f.keys.card+2*(pre.length+(m::suf).length)+2) ∧
      Pair t pre (m::suf) q z l b f ∧ pivot t m ∧ t.reg 29 = .scalar 1 ∧
      w+scale*(q+z) ≤ scale*p+splitFund (pre.length+(m::suf).length)+67 := by
  obtain ⟨root,_,_,rt,_,_,tree,_⟩ := o.tree (by simp)
  obtain ⟨u,run,heap,rr,ip,ready⟩ := cut_init o r pt rank flag
  obtain ⟨v,l,b,q,z,k,go,h,d,df,left,right,fee,_⟩ := splitAtLogRoutine_runs
    (s:=u.base (R:=28) (K:=4)) tree (heap.trans o.heap) o.disj (rr.trans rt) ip
  have br := splitAtRoutine.bank_runs (u.extra (R:=28) (K:=4)) go
  rw [Store.extend_base] at br
  have mid := protect_runs cutPorts (by decide) br
  obtain ⟨t,fin,pair,piv,fl⟩ := cut_end (v:=v.extend (u.extra (R:=28) (K:=4))) ready h d df left right
  have sz := o.size_le
  rw [List.length_append] at sz
  have bound := Run.output mid
  have log := Nat.log_le_self 2 (min pre.length (m::suf).length+1)
  have cost := Nat.mul_le_mul_left C_split (show 1+Nat.log 2 (min pre.length (m::suf).length+1)
    ≤ pre.length+(m::suf).length+2 by omega)
  change k+scale*(q+z) ≤ scale*p+_ at fee
  refine ⟨t,_,l,b,q,z,((lifted run).seq (mid.seq (lifted fin))).mono le_rfl ?_,pair,piv,fl,?_⟩
  · unfold C_sp at *;omega
  · rw [splitFund,show cutPorts.length = 10 from rfl];omega

theorem split_runs (o : OpenTreeRep s xs p a f) (r : pivot s m)
    (pt : s.reg 1 = .ptr m.addr) (rank : s.reg 15 = num i) (flag : s.reg 29 = .scalar 1)
    (lo : 0 < i) (idx : xs[i-1]? = some m) :
    ∃ t z w, Run splitCode s t w (f.keys.card+2*xs.length+3) ∧
      Output t ((values xs).take i) ((values xs).drop (i-1)) m f z ∧
      w+z ≤ scale*p+splitFund xs.length+insertFee+100 := by
  obtain ⟨_,_,pre,suf,_,_,_,eq,n,take,drop,_⟩ := prepareSplit_runs o lo idx pt r.1 r.2
  subst xs i
  obtain ⟨v,k,l,b,q,j,run,pair,piv,fl,fee⟩ := cut_runs o r pt rank flag
  have ord := o.sorted
  rw [List.map_append,List.pairwise_append] at ord
  have lt : ∀ x ∈ pre, x.key < m.key := fun x hx =>
    ord.2.2 _ (List.mem_map_of_mem hx) _ (by simp)
  obtain ⟨t,z,w,go,out,cost⟩ := copyRight_runs pair piv fl lt
  rw [List.length_append]
  refine ⟨t,z,_,(run.seq go).mono le_rfl (by omega),?_,by omega⟩
  unfold values at *
  rw [←List.map_take,←List.map_drop,take,drop,List.map_append]
  exact out

theorem answer_of_output {es : Entries} {c : ProtectedColoring es.length} {t : Color.State}
    {z : ℕ} {closed : SplitterIO.ClosedRep} (hit : c.Uncolored i)
    (idx : es[i-1]? = some (m.key,m.payload))
    (out : Output (base t) (es.take i) (es.drop (i-1)) m f z) :
    SplitterIO.Reply closed scale es c t f z := by
  obtain ⟨lo,hi⟩ := hit.real
  obtain ⟨flag,pr,l,b,q,j,eq,d,df,left,right,val⟩ := out
  refine .inr ⟨flag,i,(m.key,m.payload),l,b,q,j,hit,?_,?_,pr.1,pr.2,eq,d,df,left,right,val⟩
  · rw [List.getLast?_eq_getElem?,List.length_take,min_eq_left hi,
      List.getElem?_take_of_lt (by omega)]
    exact idx
  · rw [List.head?_drop];exact idx

end DCH.Unified.Merger.Splitter.Full
