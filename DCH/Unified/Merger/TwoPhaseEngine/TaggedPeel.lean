module
public import DCH.Unified.Merger.TwoPhaseEngine.Source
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

def westStep : Splitter.Micro := .seqList [.copy 17 16,.copy 4 17,.copy 3 20,.copy 3 21]
def eastStep : Splitter.Micro := .seqList [.copy 19 18,.copy 4 19]

def dispatch (body rest : Splitter.Micro) : List ℝ → Splitter.Micro
  | [] => rest
  | x::xs => .seq (.const x 2) (.ifEq 1 2 body (dispatch body rest xs))

/-- Search nodes encode real tags as 0, 1, 2. The odd remaining codes
name west guards. Field 7 holds the locator to retain in a guard slot. -/
def visit : Splitter.Micro := .seqList [
  .read 31 2 1,.read 31 4 3,.read 31 7 4,
  dispatch (.copy 3 21) (dispatch westStep eastStep [3,5,7,9]) [0,1,2],.copy 3 31]
def loop : Splitter.Code := repeatWhileNeq 31 30 27 (visit.toRoutine 27)

variable {s : Splitter.Mem} {z : Peel} {v : Loc}
  {pre vs post lane : List Loc} {j : PointerBridgeSearch.Links}

theorem visit_runs (path : Tagged s.heap lane j) (eq : lane = pre ++ v::vs)
    (ptr : s.reg 31 = .ptr v.node) (fit : z.fits s) :
    ∃ t, (visit.toRoutine 27).Runs s t 60 s.size ∧ t.heap = s.heap ∧
      (z.add v (after vs)).fits t ∧ t.reg 31 = after vs ∧ t.reg 30 = s.reg 30 := by
  obtain ⟨l,r,_,_,rd⟩ := TaggedLane.read path eq
  suffices ∃ t, visit.exec s = some t ∧ t.heap = s.heap ∧
      (z.add v (after vs)).fits t ∧ t.reg 31 = after vs ∧ t.reg 30 = s.reg 30 by
    obtain ⟨t,ex,h⟩ := this
    exact ⟨_,(Step.sound _ _ ex).1.mono (by decide) le_rfl,h⟩
  obtain ⟨⟨a,b',d,e⟩,f,g⟩ := fit
  have code : searchRow v (before pre) (after vs) l r 2 = .scalar v.point.tag.code := rfl
  have next : searchRow v (before pre) (after vs) l r 4 = after vs := rfl
  have loc : searchRow v (before pre) (after vs) l r 7 = .ptr v.addr := rfl
  simp +decide [visit,Step.seqList,Step.exec,ptr,rd,code,next,loc,Store.put,dispatch,
    westStep,eastStep]
  cases tag : v.point.tag
  all_goals try (rename_i bd; rcases bd with ⟨layer,sd⟩; cases layer <;> cases sd)
  all_goals norm_num [Peel.fits,Slots.read,Peel.add,West,ColumnRay.Inner,Store.put,a,b',d,e,f,g,
    pad,tag,Tag.code,boundaryIdx]
  all_goals rfl

def walkNodes (post : List Loc) : List Loc → Peel → Peel
  | [], z => z
  | v::vs, z => walkNodes post vs (z.add v (after (vs++post)))

theorem loop_runs (path : Tagged s.heap lane j) (eq : lane = pre ++ vs ++ post)
    (ptr : s.reg 31 = after (vs ++ post)) (stop : s.reg 30 = after post) (fit : z.fits s) :
    ∃ t, loop.Runs s t (62*vs.length+1) s.size ∧ t.heap = s.heap ∧
      (walkNodes post vs z).fits t := by
  induction vs generalizing s pre z with
  | nil => exact ⟨_,whileNeq_done (ptr.trans stop.symm),rfl,fit⟩
  | cons v vs ih =>
    have ne : s.reg 31 ≠ s.reg 30 := by
      rw [ptr,stop]
      have nd := path.nd
      rw [eq,List.map_append,List.map_append] at nd
      cases post with
      | nil => simp [after,DCH.Unified.JoinDelete.optPtr]
      | cons y ys =>
        have sep := (List.nodup_append.mp nd).2.2
        exact fun e => sep v.node (by simp) y.node (by simp) (Word.ptr.inj e)
    obtain ⟨u,go,hu,a,c,d⟩ := visit_runs (v:=v) (vs:=vs++post) (pre:=pre)
      path (by simpa using eq) ptr fit
    obtain ⟨t,run,ht,out⟩ := ih (s:=u) (hu.symm ▸ path) (pre:=pre++[v])
      (by simpa using eq) c (d.trans stop) a
    exact ⟨_,(whileNeq_step ne go run).mono (by simp;omega) (by simp [Store.size,hu]),
      ht.trans hu,out⟩

end TaggedBuild
end DCH.Unified.Merger.TwoPhaseEngine
