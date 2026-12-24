module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedDemotion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TaggedLane

def TaggedLanes (heap : Heap) (J : Inputs) (G : Finset Point) :=
  ∀ d, ∃ (vs : List Loc) (jump : PointerBridgeSearch.Links),
    vs.map Loc.point = source J G d ∧ Tagged heap vs jump ∧ ∀ v ∈ vs, Live heap v

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem TaggedLane.Live.embed {v : Loc} {k : Heap} (sp : Split k h f) (live : Live h v) :
    Live k v := by
  obtain ⟨⟨_,lk,ptr⟩,rec_,⟨_,rd,inc,cut⟩,record⟩ := live
  exact ⟨⟨_,sp.read lk,ptr⟩,rec_,⟨_,sp.read rd,inc,cut⟩,sp.read record⟩

theorem TaggedLane.Tagged.embed {vs : List Loc} {k : Heap} {j : PointerBridgeSearch.Links}
    (sp : Split k h f) (chain : Tagged h vs j) : Tagged k vs j :=
  ⟨chain.toLayout,fun i hi => sp.read (chain.nodeRow i hi)⟩

theorem demoted_same {v : Loc} {vs : List Loc} (off : v ∉ vs) :
    vs.map (demoted v) = vs := by
  refine (List.map_congr_left (g:=id) (fun w m => ?_)).trans (List.map_id _)
  simp [demoted,show w ≠ v from fun e => off (e ▸ m)]

theorem tagged_flip (out : CleanSplice D r I K u cost b p xs J G true pkt h f x a lo hi t) :
    TaggedLanes t.heap J G := by
  obtain ⟨v,s,y,w,saved,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,log,_⟩ := st.history
  obtain ⟨chains,_,rows⟩ := old_rows st
  obtain ⟨_,q,lk,sp,_⟩ := joined.result
  obtain ⟨l,r,span,cur⟩ := out.plan.current
  have mv : a.pivot ∈ x.lane b := by simp [span]
  have mp := inAll mv
  intro d
  obtain ⟨j,chain⟩ := demoted_tagged live.graph mp (fun _ m => inAll m) (chains d) lk
  refine ⟨_,j,?_,chain.embed sp,?_⟩
  · by_cases side : d = b
    · subst d
      have eq : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r := by simp [span]
      have nd := lane_nodup live.graph b
      rw [eq] at nd ⊢
      have left : a.pivot ∉ l ++ [lo] := fun m =>
        (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
      have right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      rw [List.map_append,List.map_cons,demoted_same left,demoted_same right,
        show demoted a.pivot a.pivot = lowerLoc a.pivot by simp [demoted]]
      simpa using cur _ (out.plan.lower rfl)
    have off : a.pivot ∉ x.lane d := fun m =>
      side ((lane_side live.graph m).symm.trans (lane_side live.graph mv))
    rw [demoted_same off,show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
    exact out.plan.other
  intro z mz
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  obtain ⟨cache,index⟩ := rows w (inAll mw)
  exact Live.embed sp (demoted_live live log mp (inAll mw) cache index)

end DCH.Unified.Merger.DisjointCoreWindow
