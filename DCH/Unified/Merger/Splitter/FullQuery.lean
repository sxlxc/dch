module
public import DCH.Unified.Merger.Splitter.FullOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def repack (j : Bool) := seq (liftCode testInit) (branch 29 27 (liftCode (wrap j)) noop)
def tagged (j : Bool) (o : Program) :=
  seq (if j then queryJoined o else querySingle o) (repack j)
def selectCode (o : Program) := branch 29 28 (tagged false o) (tagged true o)
def liveQuery (o : Program) := seq (liftCode unwrap) (selectCode o)
def emptyCode := liftCode (Assignment.routine (.clear 29) 10)
def query (o : Program) := seq (liftCode testInit) (branch 0 27 emptyCode (liveQuery o))

variable {s : Mem} {es : Entries} {old c : ProtectedColoring es.length}
  {a f : Rows} {p cost : ℕ} {oracle : Program} {j : Bool}

theorem repack_runs (ans : Answer (body j) es c s f p) :
    ∃ t, Run (repack j) s t 14 (s.size+1) ∧ Answer closed es c t f p := by
  let v := s.put 27 .nil
  have init : Run (liftCode testInit) s v 1 s.size := clear_test s
  have vs : v.size = s.size := rfl
  rcases ans with ⟨flag,cov,h,heap,d,r⟩ | ⟨i,m,hit,idx,fl,pr,l,b,q,z,eq,dis,df,left,right,val⟩
  · have rv : body j (v.reg 0) es c p h := by simpa +decide [v,Store.put] using r
    obtain ⟨t,g,run,out,dg,fl,rep⟩ := wrap_runs j rv heap d
    have test : v.reg 29 = v.reg 27 := by simp +decide [v,Store.put,flag]
    exact ⟨t,(init.seq (Run.yes test (lifted run))).mono le_rfl (by omega),
      .inl ⟨fl,cov,g,out,dg,rep⟩⟩
  · have test : v.reg 29 ≠ v.reg 27 := by simp +decide [v,Store.put,fl]
    refine ⟨v,(init.seq (Run.no test (lifted (Routine.skip_runs v)))).mono (by decide) (by omega),
      .inr ⟨i,m,hit,idx,?_,?_,l,b,q,z,eq,dis,df,?_,?_,val⟩⟩
    all_goals simp +decide [v,Store.put,fl,pivot,pr.1,pr.2,left,right]

def queryFee := treeFee + joinedFee + 15

theorem tagged_runs (r : body j (s.reg 0) es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (tagged j oracle) s t w (f.keys.card+C scale*(1+es.length)+10) ∧
      Answer closed es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+queryFee) := by
  cases j
  · obtain ⟨v,z,w,run,ans,fee⟩ := query_single r heap d hm o
    obtain ⟨t,go,out⟩ := repack_runs (j:=false) ans
    have := Run.output run
    refine ⟨t,z,_,(run.seq go).mono le_rfl (by omega),out,?_⟩
    rw [queryFee]
    simp only [Nat.mul_add] at fee ⊢
    omega
  · obtain ⟨v,z,w,run,ans,fee⟩ := joined_query r heap d hm o
    obtain ⟨t,go,out⟩ := repack_runs (j:=true) ans
    have := Run.output run
    refine ⟨t,z,_,(run.seq go).mono le_rfl (by rw [C,Nat.add_mul];omega),out,?_⟩
    rw [queryFee]
    simp only [Nat.mul_add] at fee ⊢
    omega

theorem select_runs (r : body j (s.reg 0) es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c)
    (flag : s.reg 29 = .scalar (number j)) (unit : s.reg 28 = .scalar 1) :
    ∃ t z w, Run (selectCode oracle) s t (w+1) (f.keys.card+C scale*(1+es.length)+10) ∧
      Answer closed es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+queryFee) := by
  obtain ⟨t,z,w,run,out,fee⟩ := tagged_runs r heap d hm o
  have := Run.input run
  refine ⟨t,z,w,?_,out,fee⟩
  cases j
  · exact (Run.yes (flag.trans unit.symm) run).mono le_rfl (by omega)
  · have ne : s.reg 29 ≠ s.reg 28 := by norm_num [flag,unit,number]
    exact (Run.no ne run).mono le_rfl (by omega)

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
  rcases r with ⟨nil,eq,rfl,rfl⟩ | ⟨j,x,b,hdr,rep⟩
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
  obtain ⟨y,run,hy,dis,root,flag,unit,red,blue⟩ := unwrap_runs hv heap d
  rw [←root] at rep
  have co : EntryOracle oracle cost f (y.reg 4) (y.reg 5) es c := by
    rw [red,blue];simpa +decide [v,Store.put] using o
  obtain ⟨t,z,w,last,out,fee⟩ := select_runs rep hy dis hm co flag unit
  obtain ⟨_,_,addr,_⟩ := hv
  have test : v.reg 0 ≠ v.reg 27 := by rw [addr];simp [v,Store.put]
  have := treeRoom es.length
  refine ⟨t,z,_,(init.seq (Run.no test ((lifted run).seq last))).mono le_rfl (by omega),out,?_⟩
  have extra : queryFee+16 ≤ cap := by unfold queryFee cap;omega
  have le := Nat.mul_le_mul_left (1+cost) extra
  rw [Nat.mul_add] at le fee ⊢
  omega

theorem query_runs (s : Color.State) (es : Entries) (old c : ProtectedColoring es.length)
    (p : ℕ) (a f : Rows) (oracle : Program) (cost : ℕ)
    (r : closed (s.reg (Color.port 0)) es old p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) (hm : old.Shrinks c)
    (o : SplitterIO.Oracle oracle cost f (s.reg (Color.port 4)) (s.reg (Color.port 5)) es c) :
    ∃ t z w, (query oracle).Runs s t w (f.keys.card+cap*(1+es.length)) ∧
      SplitterIO.Reply closed scale es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+cap) := by
  obtain ⟨v,z,w,run,out,fee⟩ := query_base_runs (s:=base s) r heap d hm o
  obtain ⟨e,go⟩ := run (s.extra (R:=32))
  rw [base,Store.extend_base] at go
  refine ⟨_,z,w,go,?_,fee⟩
  have ans : Answer closed es c (base (v.extend e)) f z := by
    rw [base,Store.base_extend];exact out
  rcases ans with pause | ⟨i,m,hit,idx,res⟩
  · exact .inl pause
  exact answer_of_output hit idx res

end DCH.Unified.Merger.Splitter.Full
