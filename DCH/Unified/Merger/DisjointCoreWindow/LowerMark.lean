module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerCommit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

def lowerMark : Routine R_win 10 :=
  .seq (win 8) ((isolatePivot.toRoutine 8).bank spare)
    (.seq (win 8) markDistinctRoutine ((commitPivot.toRoutine 8).bank spare))

structure Lowered (x : Data) (a : Anchors) (lo hi : Loc) (rec_ : IncidentRec)
    (s t : Store R_win 10) (w g : Heap) : Prop where
  shape : ∃ q, w.lookup a.pivot.node = some q ∧ g = loweredHeap w a rec_ q
    (winnerWord x lo a.pivot hi (lowerLoc a.pivot).point)
  keep : KeepsPorts s t
  hull : t.reg (win 20) = a.preHull ∧ t.reg (win 21) = a.postHull
  locs : t.reg (win 22) = a.loLoc ∧ t.reg (win 23) = a.hiLoc
  bit : t.reg (markBank centerAliveReg) = .scalar (if flag x a lo hi (singlePatch a) then 1 else 0)

theorem lowerMark_runs (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab) :
    ∃ t g, lowerMark.Runs s t (168 + 3 * predClock polyOrient) s.size ∧
      Split t.heap g (saved ∪ f) ∧ Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨l,r,span⟩ := prep.near.span
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read ((old_rows st).1 b)
    (show x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r by simp [span])
  obtain ⟨q,read,_⟩ := st.pivot.1.node
  have eq := Option.some.inj (read.symm.trans lk)
  obtain ⟨z,one,hp,prev,next,save,cur,patch⟩ := isolatePivot_runs (s:=s) (a:=a)
    st.nodes.1 (st.heap.read read) (by rw [eq];rfl) (by rw [eq];rfl)
  obtain ⟨left,mid,right⟩ := isolated_candidates st hp save
  obtain ⟨y,two,out,bit,keep⟩ := markDistinctRoutine_runs cur patch left mid right
  let owner := winnerWord x lo a.pivot hi (lowerLoc a.pivot).point
  have heap : y.heap = s.heap.insert a.pivot.node (Function.update (isolatedRow q) 3 owner) := by
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = a.pivot.node
    · subst i
      obtain ⟨row,old,new⟩ := out.rows _ List.mem_cons_self
      change z.heap.lookup a.pivot.node = some row at old
      rw [hp,Finmap.lookup_insert] at old
      cases Option.some.inj old
      rw [Finmap.lookup_insert];exact new
    rw [out.away _ (by simp [singlePatch,e]),hp,Finmap.lookup_insert_of_ne _ e,
      Finmap.lookup_insert_of_ne _ e]
  obtain ⟨t,three,part,regs,hull,post,lo',hi',alive⟩ := commitPivot_runs st.pivot.1 st.heap
    prep.point read heap ((keep _).trans ((save 16 (by decide) (by decide)).trans st.nodes.1))
    ((keep _).trans prev) ((keep _).trans next)
  refine ⟨t,_,(Routine.seq_runs (win 8) one (Routine.seq_runs (win 8) two three)).mono ?_
    (max_le le_rfl (max_le one.output_size (two.output_size.trans one.output_size))),
    part,⟨q,read,rfl⟩,fun i n m k => (regs i n m k).trans ((keep i).trans (save i n k)),
    ⟨hull,post⟩,⟨lo',hi'⟩,alive.trans bit⟩
  simp only [singlePatch,List.length_cons,List.length_nil,markStepClock]
  omega

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
