module
public import DCH.Unified.Merger.SplitterFast.Reply
public import DCH.Unified.Merger.SplitterFast.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (number testInit clear_test emptyCode)

def queryFee := singleFee+joinedFee
def selectCode (o : Program) := branch 29 28 (querySingle o) (queryJoined o)
def liveQuery (o : Program) := seq (liftCode unpack) (selectCode o)
def query (o : Program) := seq (liftCode testInit) (branch 0 27 emptyCode (liveQuery o))

variable {s u : Mem} {v : Regs} {es : Entries} {old c : ProtectedColoring es.length}
  {a f : Rows} {p cost : ℕ} {oracle : Program} {j : Bool}

theorem select_runs (ne : es ≠ []) (k : Restored u s v j) (r : body j v es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (selectCode oracle) s t (w+1) (f.keys.card+2*es.length+9) ∧
      Answer closed es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+queryFee) := by
  cases j
  · obtain ⟨t,z,w,run,out,fee⟩ := single_query k r heap d hm o
    have := Full.Run.input run
    exact ⟨t,z,w,(Run.yes (k.tag.trans k.unit.symm) run).mono le_rfl (by omega),
      out.map (fun _ _ h => .inr ⟨ne,false,h⟩),
      fee.trans (Nat.mul_le_mul_left _ (by unfold queryFee;omega))⟩
  · obtain ⟨t,z,w,run,out,fee⟩ := joined_query k r heap d hm o
    have := Full.Run.input run
    have diff : s.reg 29 ≠ s.reg 28 := by norm_num [k.tag,k.unit,number]
    exact ⟨t,z,w,(Run.no diff run).mono le_rfl (by omega),
      out.map (fun _ _ h => .inr ⟨ne,true,h⟩),
      fee.trans (Nat.mul_le_mul_left _ (by unfold queryFee;omega))⟩

theorem query_base_runs (r : closed (s.reg 0) es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (query oracle) s t w (f.keys.card+cap*(1+es.length)) ∧
      Answer closed es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+cap) := by
  let v := s.put 27 .nil
  have init : Run (liftCode testInit) s v 1 s.size := clear_test s
  have vs : v.size = s.size := rfl
  have size : s.size ≤ f.keys.card+cap*(1+es.length) := by
    rw [Store.size,heap,rows_union_card d];have := space r;omega
  rcases r with ⟨nil,eq,rfl,rfl⟩ | ⟨ne,j,x,b,hdr,rep⟩
  · have test : v.reg 0 = v.reg 27 := by simp +decide [v,Store.put,nil]
    have empty : Run emptyCode v (v.put 29 .nil) 1 v.size := lifted (Assignment.runs rfl)
    have cov (i : ℕ) (hi : c.Uncolored i) : False := by
      obtain ⟨lo,up⟩ := hi.real
      rw [eq,List.length_nil] at up;omega
    refine ⟨_,0,_,(init.seq (Run.yes test empty)).mono le_rfl (by omega),
      .inl ⟨by simp [Store.put],cov,∅,heap,d,.inl ⟨by simp +decide [v,Store.put,nil],eq,rfl,rfl⟩⟩,?_⟩
    have := Nat.le_mul_of_pos_left cap (by omega : 0 < 1+cost)
    have := cap_min
    rw [Nat.mul_zero,Nat.zero_add];omega
  have hv : Header j (v.reg 0) x b a := by simpa +decide [v,Store.put] using hdr
  obtain ⟨y,run,hy,dis,k⟩ := unpack_runs hv heap d
  have co : EntryOracle oracle cost f (y.reg 4) (y.reg 5) es c := by
    rw [k.red,k.blue];simpa +decide [v,Store.put] using o
  obtain ⟨t,z,w,last,out,fee⟩ := select_runs ne k rep hy dis hm co
  obtain ⟨_,addr,_⟩ := hv
  have test : v.reg 0 ≠ v.reg 27 := by rw [addr];simp [v,Store.put]
  have := room es.length
  refine ⟨t,z,_,(init.seq (Run.no test ((lifted run).seq last))).mono le_rfl (by omega),out,?_⟩
  have extra : queryFee+40 ≤ cap := by unfold queryFee cap;omega
  have le := Nat.mul_le_mul_left (1+cost) extra
  rw [Nat.mul_add] at le fee ⊢
  omega

theorem query_runs (s : Color.State) (es : Entries) (old c : ProtectedColoring es.length)
    (p : ℕ) (a f : Rows) (oracle : Program) (cost : ℕ)
    (r : closed (s.reg (Color.port 0)) es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : SplitterIO.Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) es c) :
    ∃ t z w, (query oracle).Runs s t w (f.keys.card+cap*(1+es.length)) ∧
      Reply closed es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+cap) := by
  obtain ⟨v,z,w,run,out,fee⟩ := query_base_runs (s:=base s) r heap d hm o
  obtain ⟨e,go⟩ := run (s.extra (R:=32))
  rw [base,Store.extend_base] at go
  refine ⟨_,z,w,go,?_,fee⟩
  have ans : Answer closed es c (base (v.extend e)) f z := by
    rw [base,Store.base_extend];exact out
  exact toReply ans
