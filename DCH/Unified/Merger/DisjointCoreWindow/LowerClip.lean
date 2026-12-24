module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerLanes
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

def lowerClip : Routine R_win 10 := .seq (win 8) lowerMark retireMarked

theorem lowerClip_runs
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (model : CleanSplice D r I K u cost b p xs J G true pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G true) (chords : Chords x b) :
    ∃ t g, lowerClip.Runs s t (205 + 3 * predClock polyOrient) s.size ∧
      Split t.heap g (saved ∪ f) ∧ Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g ∧
      ∀ᶠ τ in levels, expired x τ b ((painted τ J G).side b).toFinset = ∅ := by
  obtain ⟨z,g,one,sp,post⟩ := lowerMark_runs st
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  have all := keeps_all model edit chords (by cases edit;simp)
  obtain ⟨τ,⟨view,tst,fresh⟩,owns,empty⟩ :=
    ((splice_geometry model edit).and ((allOwners model edit).and all)).exists
  have pts : (singlePatch a).map Prod.snd = packet true b xs := model.plan.lower rfl
  rw [← pts] at fresh owns
  have test := marked_flag live.graph tst fresh owns
  have ready := (lower_frame st post).2.2
  have skip : ¬proceed (setup z) tests := by
    rw [proceed_iff ready post.bit,← tst.nonempty live.graph test,empty];simp
  have last := finish (s:=z) (gate_skip skip)
  have bit : (setup z).reg (markBank centerAliveReg) = z.reg (markBank centerAliveReg) := by
    simp +decide [setup,Store.put,centerAliveReg,oneReg,nilReg,markReg]
  exact ⟨_,g,(Routine.seq_runs (win 8) one last).mono (by omega) (max_le le_rfl one.output_size),
    sp,⟨post.shape,fun i m n k => (setup_keep z i).trans (post.keep i m n k),
      ⟨(setup_keep z _).trans post.hull.1,(setup_keep z _).trans post.hull.2⟩,
      ⟨(setup_keep z _).trans post.locs.1,(setup_keep z _).trans post.locs.2⟩,
      bit.trans post.bit⟩,all⟩

theorem Lowered.keys {rec_ : IncidentRec}
    (post : Lowered x a lo hi rec_ s t w g) (rd : PivotRows a rec_ w) : g.keys = w.keys := by
  obtain ⟨q,lk,rfl⟩ := post.shape
  simp only [loweredHeap,lowerRows,keys_insert_eq,Finset.insert_eq_of_mem
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.cache)),
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)),
    Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd.loc))]

theorem lower_names
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (model : CleanSplice D r I K u cost b p xs J G true pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G true) (keys : t.heap.keys = s.heap.keys) :
    LaneNames I J G b true p xs u u x a lo hi t.heap := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨l,r',span,cur⟩ := model.plan.current
  have addr (q : Loc) (m : q ∈ x.all) : q.addr ∈ t.heap := by
    obtain ⟨_,⟨_,lk,_⟩,_⟩ := (old_rows st).2.2 q m
    rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
    exact Finmap.mem_of_lookup_eq_some (st.heap.read lk)
  refine ⟨?_,fun _ => rfl,model.plan.other,l,r',[lowerLoc a.pivot],span,model.plan.lower rfl,
    ?_,cur _ (model.plan.lower rfl),?_,fun _ => rfl⟩
  · intro q m _
    obtain ⟨z,mz,_,e⟩ := prep.logic.names q m
    exact ⟨rfl,e ▸ addr _ (inAll mz)⟩
  · intro z m;obtain rfl := List.mem_singleton.mp m
    exact addr a.pivot (inAll (b:=b) (by simp [span] : a.pivot ∈ x.lane b))
  intro q m n
  have mp := edit.pivot.1
  cases edit
  exact (n ((List.mem_singleton.mp m).symm ▸ mp)).elim

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
