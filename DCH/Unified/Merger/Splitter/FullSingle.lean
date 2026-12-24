module
public import DCH.Unified.Merger.Splitter.JoinedQuery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def Single (w : Word) (es : Entries) (c : ProtectedColoring es.length) (phi : ℕ) (h : Rows) :=
  es ≠ [] ∧ ∃ p, EntriesRep scale w es c p h ∧ phi = p+splitFund es.length

def treeFee := C scale + insertFee + 120
def treeBudget := C scale + 2*C_split

variable {s : Mem} {xs : List Item} {es : Entries} {old c : ProtectedColoring es.length}
  {a f : Rows} {p cost : ℕ} {oracle : Program}

theorem close_single (u : OpenTreeRep s xs p a f) (ne : xs ≠ []) :
    ∃ t z h w, closeTreeRoutine.Runs s t w (f.keys.card+C scale*(1+xs.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ Single (t.reg 0) _ (SplitterIO.allBoth (values xs)) z h ∧
      w+z ≤ scale*p+treeBudget*(1+xs.length) := by
  obtain ⟨t,q,h,w,go,heap,d,r,fee⟩ := close_entries scale u
  refine ⟨t,q+splitFund (values xs).length,h,w,go,heap,d,⟨by simp [values,ne],q,r,rfl⟩,?_⟩
  simp only [values,List.length_map,treeBudget,splitFund,Nat.add_mul,Nat.mul_add,Nat.mul_one,
    Nat.mul_assoc] at fee ⊢
  omega

def testInit : Code := Assignment.routine (.clear 27) 10
def noop := liftCode (Routine.skip 32 10)
def querySingle (o : Program) := seq (queryTreeRoutine o)
  (seq (liftCode testInit) (branch 29 27 noop splitCode))

theorem clear_test (s : Mem) : Run (liftCode testInit) s (s.put 27 .nil) 1 s.size :=
  lifted (Assignment.runs rfl)

theorem query_single (r : Single (s.reg 0) es old p a) (heap : s.heap = a ∪ f)
    (dis : a.Disjoint f) (hm : old.Shrinks c)
    (o : EntryOracle oracle cost f (s.reg 4) (s.reg 5) es c) :
    ∃ t z w, Run (querySingle oracle) s t w (f.keys.card+C scale*(1+es.length)) ∧
      Answer Single es c t f z ∧ w+(1+cost)*z ≤ (1+cost)*(p+treeFee) := by
  obtain ⟨ne,j,⟨xs,eq,rep⟩,val⟩ := r
  obtain ⟨v,q,due,k,run,out,fee⟩ := query_base rep heap dis (c:=reindex c (size_eq eq))
    ⟨hm.1,hm.2⟩ (o.items eq)
  rw [size_eq eq] at run
  have sz := Run.output run
  rcases out with ⟨flag,cov,rfl,h,hv,dh,b⟩|⟨flag,i,m,r,l,hit,lo,_,idx,pt,_,rank,key,pay,op,rfl,_,_⟩
  · let t := v.put 27 .nil
    have fl : t.reg 29 = .nil := by simp +decide [t,Store.put,flag]
    have end_ : Run (branch 29 27 noop splitCode) t t 1 t.size :=
      (Run.yes (by simp +decide [t,Store.put,flag] : t.reg 29 = t.reg 27)
        (lifted (Routine.skip_runs t))).mono le_rfl (by simp)
    have ts : t.size = v.size := rfl
    refine ⟨t,q+splitFund es.length,_,(run.seq ((clear_test v).seq end_)).mono le_rfl (by omega),
      .inl ⟨fl,cov,h,hv,dh,ne,q,⟨xs,eq,?_⟩,rfl⟩,?_⟩
    · simpa +decide [t,Store.put] using b
    · rw [val,treeFee]
      simp only [Nat.mul_add,add_zero] at fee ⊢
      omega
  · have same : v.put 27 .nil = v := by rw [←op.null];simp [Store.put]
    have ini := clear_test v
    rw [same] at ini
    obtain ⟨t,z,w,go,ans,paid⟩ := split_runs op ⟨key,pay⟩ pt rank flag lo idx
    rw [size_eq eq] at go paid
    rw [eq] at ans
    have mark : es[i-1]? = some (m.key,m.payload) := by rw [←eq,values,List.getElem?_map,idx];rfl
    have ne' : v.reg 29 ≠ v.reg 27 := by simp [flag,op.null]
    have charge := Nat.mul_le_mul_left (1+cost) paid
    have time := Nat.le_mul_of_pos_left w (by omega : 0 < 1+cost)
    refine ⟨t,z,_,(run.seq (ini.seq (Run.no ne' go))).mono le_rfl ?_,
      .inr ⟨i,m,hit,mark,ans⟩,?_⟩
    · rw [C,Nat.add_mul] at sz ⊢;omega
    · rw [val,treeFee]
      simp only [Nat.mul_add] at charge fee ⊢
      omega

end DCH.Unified.Merger.Splitter.Full
