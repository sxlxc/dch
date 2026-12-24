module
public import DCH.Unified.Merger.DisjointCoreWindow.JoinedSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open TaggedLane
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem tagged_replacement
    (out : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi t) :
    TaggedLanes t.heap J G := by
  obtain ⟨v,s,y,w,saved,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨chains,free,_⟩ := old_rows st
  obtain ⟨l,r,span,cur⟩ := out.plan.current
  have eq : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r := by simp [span]
  have nd := lane_nodup live.graph b
  rw [eq] at nd
  have sub : (l ++ [lo]) ++ hi :: r ⊆ remaining x a.pivot := by
    intro z m
    apply mem_remaining.mpr
    constructor
    · apply inAll (b:=b)
      rw [eq]
      exact (List.mem_append.mp m).elim (List.mem_append_left _)
        (fun e => List.mem_append_right _ (.tail _ e))
    rintro rfl
    rcases List.mem_append.mp m with left|right
    · exact (List.nodup_append.mp nd).2.2 _ left _ List.mem_cons_self rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 right
  obtain ⟨k,ys,e,o,pts,frame⟩ := joining (remnant st)
    (b:=b) (D:=D) (xs:=xs) (s:=mainBank y) (t:=mainBank t) (f:=saved ∪ f)
    (a:=lo) (c:=hi) joined.result (sub (by simp)) (sub (by simp))
  have main := chains b
  rw [eq] at main free
  have diff (z) (m : z ∈ x.lane (!b)) (q) (n : q ∈ x.lane b) : z.node ≠ q.node := by
    intro same
    have equal := (nodeInj live.graph (inAll m) (inAll n)).mp same
    have false_ := (lane_side live.graph m).symm.trans
      (equal ▸ lane_side live.graph n : z.side = b)
    cases b <;> contradiction
  have other : x.lane (!b) ⊆ remaining x a.pivot := by
    intro z m
    exact mem_remaining.mpr ⟨inAll m,fun e => diff z m a.pivot (by simp [span]) (congrArg _ e)⟩
  intro d
  by_cases side : d = b
  · subst d
    obtain ⟨jump,chain⟩ := o.changed main free sub
    refine ⟨_,jump,cur _ pts,chain.embed frame,fun z m => Live.embed frame (o.live ?_)⟩
    rcases List.mem_append.mp m with left|right
    · exact (List.mem_append.mp left).imp_left fun e => sub (List.mem_append_left _ e)
    exact .inl (sub (List.mem_append_right _ right))
  rw [show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
  have chain := o.unchanged (chains (!b)) other (fun z m =>
    ⟨diff z m lo (by simp [span]),diff z m hi (by simp [span])⟩)
  exact ⟨_,_,out.plan.other,chain.embed frame,fun _ m => Live.embed frame (o.live (.inl (other m)))⟩

theorem spliced_tagged_lane
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    TaggedLanes t.heap J G := by
  cases flip
  · exact tagged_replacement out
  exact tagged_flip out

theorem taggedSplice_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi, (cleanSpliceRoutine flip).Runs s t (56987 + 96*xs.length)
      (C_core * volume I + f.keys.card + 12 + 4*xs.length) ∧ TaggedLanes t.heap J G ∧
      IndexedSpliceOutput D r I K u u' cost b p xs J G flip ((mainBank s).reg 1) h f x a lo hi t := by
  obtain ⟨t,u',x,a,lo,hi,run,out⟩ := indexedSplice_runs rep fixed edit part cur root input
  exact ⟨t,u',x,a,lo,hi,run,spliced_tagged_lane out.splice,out⟩

end DCH.Unified.Merger.DisjointCoreWindow
