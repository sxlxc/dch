module
public import DCH.Unified.Merger.SplitterFast.Close
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


open Splitter.Full (testInit number)
def disposeBody := Routine.branch (.equal 29 28) Splitter.reclaimOpenRoutine reclaimJoined
def reclaim : Code := Routine.seq 27 testInit <| Routine.branch (.equal 0 27)
  (.skip 32 10) (Routine.seq 27 unpack disposeBody)

theorem dispose_runs {j : Bool} {s u : Mem} {v : Regs} {es c p a f}
    (r : body j v es c p a) (k : Restored u s v j)
    (heap : s.heap = a ∪ f) (d : a.Disjoint f) :
    ∃ t, disposeBody.Runs s t (50*(1+a.keys.card)+1) s.size ∧ t.heap = f := by
  cases j
  · obtain ⟨_,_,_,_,b,_⟩ := Single.ready r k heap d
    obtain ⟨t,run,out⟩ := reclaimOpen_fast_runs b.rep heap d
    have test : (Comparison.equal 29 28).target s = some true := by
      simp [Comparison.target,k.tag,k.unit,number]
    exact ⟨t,(Routine.branch_runs test run).mono (by omega) (by simp),out⟩
  · obtain ⟨t,run,out⟩ := reclaim_joined k r heap d
    have test : (Comparison.equal 29 28).target s = some false := by
      norm_num [Comparison.target,k.tag,k.unit,number]
    exact ⟨t,(Routine.branch_runs test run).mono le_rfl (by simp),out⟩

theorem reclaim_runs (s : Mem) {es c p a f} (r : closed (s.reg 0) es c p a)
    (heap : s.heap = a ∪ f) (d : a.Disjoint f) :
    ∃ t, reclaim.Runs s t (cap*(1+a.keys.card)) s.size ∧ t.heap = f := by
  let v := s.put 27 .nil
  have cp : testInit.Runs s v 1 s.size := Assignment.runs rfl
  have size : v.size = s.size := rfl
  have := Nat.mul_le_mul_right (1+a.keys.card) cap_min
  rcases r with ⟨nil,_,_,rfl⟩ | ⟨_,j,x,b,hdr,rep⟩
  · have test : (Comparison.equal 0 27).target v = some true := by simp +decide [v,Store.put,Comparison.target,nil]
    exact ⟨v,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.skip_runs v))).mono
      (by omega) (by omega),by change s.heap = f;simpa using heap⟩
  have hv : Header j (v.reg 0) x b a := by simpa +decide [v,Store.put] using hdr
  obtain ⟨y,run,hy,dis,k⟩ := unpack_runs hv heap d
  obtain ⟨t,last,out⟩ := dispose_runs rep k hy dis
  have := run.output_size
  have := hdr.card
  obtain ⟨_,addr,_⟩ := hdr
  have test : (Comparison.equal 0 27).target v = some false := by
    simp +decide [Comparison.target,v,Store.put,addr]
  exact ⟨t,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.seq_runs 27 run last))).mono
    (by omega) (by omega),out⟩
