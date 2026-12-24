module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Packet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item)
open SplitterIO (allBoth)
namespace Candidate

def build : Splitter.Code := .seq 27 collect buildTree
def candidateTreeRoutine := embed build

def keys (xs : List Loc) := xs.map fun v => v.point.pt.1

theorem entries_eq (xs : List Loc) :
    (keys xs).zip (xs.map fun v => Word.ptr v.cache) = xs.map entry := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change entry v :: _ = entry v :: _
    exact congrArg (List.cons _) ih

theorem ordered {is : List Item} {xs : List Loc}
    (es : Splitter.values is = xs.map entry) (ord : (keys xs).Pairwise (· < ·)) :
    (is.map Item.key).Pairwise (· < ·) := by
  have eq := congrArg (List.map Prod.fst) es
  simp only [Splitter.values,List.map_map] at eq
  change is.map Item.key = keys xs at eq
  rwa [eq]

private theorem pay {w n c p : ℕ} (fee : w+p ≤ c*(1+n)) :
    17*n+3+1+w+p ≤ (c+17)*(1+n) := by rw [Nat.add_mul];omega

theorem build_runs {s : Splitter.Mem} {vs : List Loc}
    (seg : Segment s.heap (s.reg 1) (s.reg 0) vs.reverse)
    (ord : (keys vs).Pairwise (· < ·)) :
    ∃ t q h w, build.Runs s t w (s.size+2*vs.length+2) ∧ Split t.heap h s.heap ∧
      fastSplitter.closed (t.reg 0) (vs.map entry) (allBoth _) q h ∧
      w + (rate_sp*q + I_walk*vs.length) ≤ (treeRate+17)*(1+vs.length) := by
  obtain ⟨u,is,one,pkt,ptr,val⟩ := collect_runs seg
  rw [List.reverse_reverse] at val
  have len : is.length = vs.length := by simpa [Splitter.values] using congrArg List.length val
  obtain ⟨t,q,h,w,two,heap,sep,tree,fee⟩ := buildTree_runs pkt ptr (ordered val ord)
  rw [val] at tree
  rw [len] at fee two
  rw [List.length_reverse] at one
  exact ⟨t,q,h,_,(Routine.seq_runs 27 one two).mono le_rfl
    (max_le (by omega) le_rfl),⟨heap,sep⟩,tree,pay fee⟩

/-- The input segment is borrowed. All temporary cons cells are consumed
by ofList, so the only new ownership is the closed tree. -/
theorem candidateTreeRoutine_runs {s : State} {vs : List Loc}
    (seg : Segment s.heap ((low s).reg 1) ((low s).reg 0) vs.reverse)
    (ord : (keys vs).Pairwise (· < ·)) :
    ∃ t q h w, candidateTreeRoutine.Runs s t w (s.size+2*vs.length+2) ∧
      saved t = saved s ∧ Split t.heap h s.heap ∧
      fastSplitter.closed ((low t).reg 0) (vs.map entry) (allBoth _) q h ∧
      w + (rate_sp*q + I_walk*vs.length) ≤ (treeRate+17)*(1+vs.length) := by
  obtain ⟨u,q,h,w,run,sp,tree,fee⟩ := build_runs (s:=low s) seg ord
  obtain ⟨t,call,out,keep⟩ := embed_runs run
  refine ⟨t,q,h,w,call,keep,?_,by rwa [out],fee⟩
  change Split (low t).heap _ _
  rw [out];exact sp

end Candidate

end DCH.Unified.Merger.DisjointCoreTwoPhase
