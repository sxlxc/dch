module
public import DCH.Unified.Merger.ColumnRay.BuildLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

abbrev R_col := R_tp
abbrev StoreCol := Store R_col 10
abbrev Program := Routine R_col 10
def C_col_build := Splitter.extendCost + 13
def C_col_phi := C_col_build
def C_col_space := 2
def C_col_free := 44
def buildColumnTreeRoutine : Program := embed build
def releaseColumnTreeRoutine : Program := embed Splitter.reclaimOpenRoutine

variable {s : StoreCol} {x : Data} {b : Bool} {pre vs post : List Loc}

def Built (s : StoreCol) (vs : List Loc) (m : ℕ) :=
  ∃ t h q k, buildColumnTreeRoutine.Runs s t k (s.size+C_col_space*(1+m)) ∧
    t.heap = h ∪ s.heap ∧ h.Disjoint s.heap ∧
    ColumnTree ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) vs q h ∧
    k ≤ C_col_build*(1+m) ∧ q ≤ C_col_phi*(1+m)

theorem buildColumnTreeRoutine_saved (live : Direct.Live x s.heap b)
    (eq : x.lane b = pre ++ vs ++ post) (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post) (ord : (vs.map key).Pairwise (· < ·)) :
    ∃ t h q k, buildColumnTreeRoutine.Runs s t k (s.size+C_col_space*(1+vs.length)) ∧
    t.heap = h ∪ s.heap ∧ h.Disjoint s.heap ∧
    ColumnTree ((low t).reg 0) ((low t).reg 24) ((low t).reg 25) vs q h ∧
    k ≤ C_col_build*(1+vs.length) ∧ q ≤ C_col_phi*(1+vs.length) ∧ saved t = saved s := by
  let u := ((((((low s).put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have init : (Splitter.buildInit.toRoutine 27).Runs (low s) u 11 s.size :=
    (Step.sound _ _ (by simp [Splitter.buildInit,Step.seqList,Step.exec,u])).1
  have a : Splitter.OpenTreeRep u [] 0 ∅ s.heap := by
    refine ⟨?_,by simp [u,Store.put,low,color,Splitter.ClosedTree.base,Store.base],
      fun _ m _ => Finmap.notMem_empty m,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,Splitter.firstPtr,Splitter.lastPtr,optPtr]
    exact .empty
  obtain ⟨v,ys,q,h,k,run,o,e,cost⟩ := collect_runs a live eq ptr stop ord
  obtain ⟨t,go,out,keep⟩ := embed_runs (s:=s) (Routine.seq_runs 27 init run)
  have model : Model (v.reg 0) ys q h := by
    have sh := o.shape
    generalize v.reg 0 = r at sh ⊢
    cases sh with
    | empty => exact .inl ⟨rfl,rfl,rfl,rfl⟩
    | live hm => exact .inr ⟨_,rfl,hm⟩
  have hp : q ≤ C_pot_ins*q := Nat.le_mul_of_pos_left _ (by unfold C_pot_ins K_split;omega)
  have lim : 11+1+k+q ≤ C_col_build*(1+vs.length) := by
    rw [C_col_build,Nat.mul_add,Nat.add_mul _ 13 vs.length]
    rw [Nat.add_mul _ 10] at cost
    omega
  refine ⟨t,h,q,_,go.mono le_rfl ?_,(congrArg Store.heap out).trans o.heap,o.disj,?_,
    by omega,by unfold C_col_phi;omega,keep⟩
  · change max s.size (s.size + 2 * (0 + vs.length) + 1) ≤ _
    unfold C_col_space;omega
  rw [out,o.left,o.right]
  have rep := model.toRep
  rw [e] at rep
  simpa only [ColumnTree,entries,List.map_nil,List.nil_append,endWord,List.head?_map,List.getLast?_map,Splitter.firstPtr,Splitter.lastPtr,
    ite_true,Bool.false_eq_true,ite_false] using rep

theorem buildColumnTreeRoutine_runs (live : Direct.Live x s.heap b)
    (eq : x.lane b = pre ++ vs ++ post) (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post) (ord : (vs.map key).Pairwise (· < ·)) :
    Built s vs vs.length := by
  obtain ⟨t,h,q,k,run,hp,ds,rep,w,p,_⟩ := buildColumnTreeRoutine_saved live eq ptr stop ord
  exact ⟨t,h,q,k,run,hp,ds,rep,w,p⟩

theorem releaseColumnTreeRoutine_runs {xs : List (ℝ × Word)} {q : ℕ} {h f : Rows} {r : Word}
    (tree : Rep ((low s).reg 0) ((low s).reg 24) r xs q h)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) :
    ∃ t, releaseColumnTreeRoutine.Runs s t (C_col_free*(1+xs.length)) s.size ∧ t.heap = f := by
  obtain ⟨ys,m,rfl,l,_⟩ := tree.unpack
  have sh : Splitter.OpenShape ((low s).reg 0) ys q h ∧ h.keys.card ≤ 2*ys.length := by
    generalize (low s).reg 0 = root at m ⊢
    rcases m with ⟨rfl,rfl,rfl,rfl⟩ | ⟨_,rfl,hm⟩
    · exact ⟨.empty,by simp⟩
    exact ⟨.live hm,hm.card_le⟩
  let u := ((low s).put 1 ((low s).reg 0)).put 6 ((low s).reg 24)
  have cp : ((Step.seqList (R:=32) (F:=10) [.copy 0 1,.copy 24 6]).toRoutine 27).Runs
      (low s) u 3 s.size := (Step.sound _ _ (by simp +decide [Step.seqList,Step.exec,Store.put,u])).1
  have head : u.reg 6 = Splitter.firstPtr ys := by
    change (low s).reg 24 = _
    simpa [endWord,Splitter.firstPtr] using l
  obtain ⟨v,run,out⟩ := Splitter.reclaimTreeRoutine_runs (u:=u.base (R:=10) (K:=22))
    sh.1 head heap sep
  have br := Splitter.reclaimTreeRoutine.bank_runs (u.extra (R:=10) (K:=22)) run
  rw [Store.extend_base] at br
  obtain ⟨t,go,o,_⟩ := embed_runs (s:=s) (Routine.seq_runs 27 cp br)
  refine ⟨t,go.mono ?_ ?_,(congrArg Store.heap o).trans out⟩
  · rw [entries,List.length_map,C_col_free];omega
  change max s.size s.size ≤ s.size
  omega

end DCH.Unified.Merger.ColumnRay
