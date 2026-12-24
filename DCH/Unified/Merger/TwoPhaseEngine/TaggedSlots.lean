module
public import DCH.Unified.Merger.TwoPhaseEngine.TaggedPeel
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

namespace TaggedBuild
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open TaggedLane ColumnRay
variable {s : State} {pre vs post lane l m r : List Loc} {j : PointerBridgeSearch.Links}

def prepare : Machine := .seq (port 27)
  (embed (.seq 27 (peelInit.toRoutine 27) loop)) (savePads.toRoutine (port 27))

theorem walkNodes_append (a b post : List Loc) (z : Peel) :
    walkNodes post (a++b) z = walkNodes post b (walkNodes (b++post) a z) := by
  induction a generalizing z <;> simp [walkNodes, *]

theorem walkNodes_shape (p : Padding vs l m r) (post : List Loc) :
    let z := walkNodes post vs (initialPeel (after (vs++post)))
    z.g.left = l ∧ z.g.right = r ∧ z.start = after (m++(r++post)) ∧
      z.stop = after (r++post) := by
  have west (tail : List Loc) : ∃ g, g.left = l ∧ g.c = none ∧ g.d = none ∧
      walkNodes tail l (initialPeel (after (l++tail))) =
        (⟨g,after tail,after tail⟩ : Peel) := by
    have := p.lsize
    have h := p.west
    match l with
    | [] => exact ⟨blankSlots,rfl,rfl,rfl,rfl⟩
    | [v] => exact ⟨⟨none,some v,none,none⟩,rfl,rfl,rfl,by
        simp [walkNodes,Peel.add,h,initialPeel,blankSlots]⟩
    | [v,w] => exact ⟨⟨some v,some w,none,none⟩,rfl,rfl,rfl,by
        simp [walkNodes,Peel.add,h,initialPeel,blankSlots]⟩
    | _::_::_::_ => simp at this
  have middle (ys : List Loc) (z : Peel) (h : ∀ v ∈ ys, ColumnRay.Inner v)
      (stop : z.stop = after (ys++(r++post))) :
      walkNodes (r++post) ys z = {z with stop := after (r++post)} := by
    induction ys generalizing z with
    | nil => simp [walkNodes,← show z.stop = after (r++post) from stop]
    | cons v ys ih =>
      have i := h v List.mem_cons_self
      have nw : ¬West v := by unfold ColumnRay.Inner at i;norm_num [West,i]
      rw [walkNodes,Peel.add,ite_eq_right nw,ite_eq_left i]
      exact ih _ (fun _ a => h _ (List.mem_cons_of_mem _ a)) rfl
  obtain ⟨g,gl,gc,gd,hg⟩ := west (m++(r++post))
  simp only [p.parts,walkNodes_append,List.append_assoc,hg,middle _ ⟨g,after (m++(r++post)),after (m++(r++post))⟩ p.inner rfl]
  have := p.rsize
  have h (v) (a : v ∈ r) : ¬West v ∧ ¬ColumnRay.Inner v := by
    have e := p.east _ a
    simp [East] at e
    rcases e with e|e|e|e <;> norm_num [West,ColumnRay.Inner,e]
  match r with
  | [] | [_] | [_,_] =>
    simp [walkNodes,Peel.add,fun v m => (h v m).1,fun v m => (h v m).2,Slots.right,gc,gd]
    all_goals exact gl
  | _::_::_::_ => simp at this

theorem prepare_runs (path : Tagged s.heap lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : (low s).reg 31 = after (vs ++ post)) (stop : (low s).reg 30 = after post)
    (p : Padding vs l m r) :
    ∃ t, ∃ g : Slots, prepare.Runs s t (62*vs.length+25) s.size ∧ t.heap = s.heap ∧
      Padding vs g.left m g.right ∧ g.read (bankRegs t 16) (bankRegs t 17)
        (bankRegs t 18) (bankRegs t 19) ∧
      (low t).reg 31 = after (m++(r++post)) ∧ (low t).reg 30 = after (r++post) := by
  let u := ((((((low s).put 16 .nil).put 17 .nil).put 18 .nil).put 19 .nil).put
    20 ((low s).reg 31)).put 21 ((low s).reg 31)
  have init : (peelInit.toRoutine 27).Runs (low s) u 11 s.size :=
    (Step.sound _ _ (by simp +decide [peelInit,Step.seqList,Step.exec,u,Store.put])).1
  have fit : (initialPeel (after (vs++post))).fits u :=
    ⟨⟨rfl,rfl,rfl,rfl⟩,ptr,ptr⟩
  obtain ⟨v,go,heap,out⟩ := loop_runs (s:=u) path eq ptr stop fit
  obtain ⟨y,run,lowEq,_⟩ := embed_runs (s:=s) (Routine.seq_runs 27 init go)
  rw [←lowEq] at out
  obtain ⟨t,save,ht,slots,a,c⟩ := savePads_runs out
  obtain ⟨l',r',i,j⟩ := walkNodes_shape p post
  have hy : y.heap = s.heap := (congrArg Store.heap lowEq).trans heap
  refine ⟨_,_,(Routine.seq_runs (port 27) run save).mono (by omega) ?_,ht.trans hy,
    ?_,slots,a.trans i,c.trans j⟩
  · change max (max s.size s.size) y.size ≤ _
    simp [Store.size,hy]
  rw [l',r'];exact p

end TaggedBuild
end DCH.Unified.Merger.TwoPhaseEngine
