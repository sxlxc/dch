module
public import DCH.Unified.Merger.DisjointCoreWindow.ClipLive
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

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open TaggedLane
variable {core g saved : Heap} {gone : Finset Cut} {d : Bool} {z : Loc}

theorem Clipped.deleted (out : CleanSplice D r I K u cost b p [] J G false pkt h f x a lo hi v)
    (q : Queued x r b false a lo hi v s f zs) (clip : Clipped r x b gone s t core g)
    (sp : Split s.heap core (saved ∪ f)) (part : Split t.heap g (saved ∪ f))
    (frame : QueueFrame x r b false a lo hi s core saved) : TaggedLanes t.heap J G := by
  obtain ⟨_,_,y,_,aux,_,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨chains,free,_⟩ := old_rows st
  obtain ⟨l,r',span,cur⟩ := out.plan.current
  have eq : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r' := by simp [span]
  have nd := lane_nodup live.graph b
  rw [eq] at nd
  have sub : (l ++ [lo]) ++ hi :: r' ⊆ remaining x a.pivot := by
    intro z m
    apply mem_remaining.mpr
    have pos : z ∈ x.lane b := by rw [eq];simp at m ⊢;tauto
    refine ⟨inAll pos,?_⟩
    rintro rfl
    rcases List.mem_append.mp m with left|right
    · exact (List.nodup_append.mp nd).2.2 _ left _ List.mem_cons_self rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 right
  obtain ⟨_,ys,_,joined_,pts,embed⟩ := joining (remnant st)
    (b:=b) (D:=D) (xs:=[]) (s:=mainBank y) (t:=mainBank v) (f:=aux ∪ f)
    (a:=lo) (c:=hi) joined.result (sub (by simp)) (sub (by simp))
  have empty : ys = [] := by simpa [packet] using pts
  subst ys
  have move {lane : List Loc} {j} (chain : Tagged v.heap lane j) : Tagged t.heap lane j := by
    apply clip.tagged (ready out q sp frame) sp part ⟨_,frame.header,?_⟩
    · exact ⟨chain.toLayout,fun i lt => q.preserve (chain.nodeRow i lt)
        (.inl (by simp [TaggedBridgeSearch.taggedRow]))⟩
    intro n
    change front ((x.lane false).map Loc.addr) ≠ Word.scalar n
    unfold front
    cases ((x.lane false).map Loc.addr).head? <;> simp [optPtr]
  have keep (v) (m : v ∈ remaining x a.pivot) :=
    clip.old_live out q sp part (mem_remaining.mp m).1 (mem_remaining.mp m).2
  intro d
  by_cases side : d = b
  · subst d
    have main := chains b
    rw [eq] at main free
    obtain ⟨j,chain⟩ := joined_.changed main free sub
    exact ⟨_,j,cur _ pts,move (chain.embed embed),fun z m => keep z (sub (by simpa using m))⟩
  have diff (z) (m : z ∈ x.lane d) (u) (n : u ∈ x.lane b) : z.node ≠ u.node := by
    intro same
    have equal := (nodeInj live.graph (inAll m) (inAll n)).mp same
    exact side ((lane_side live.graph m).symm.trans (equal ▸ lane_side live.graph n : z.side = b))
  have other : x.lane d ⊆ remaining x a.pivot := by
    intro z m
    exact mem_remaining.mpr ⟨inAll m,fun e => diff z m a.pivot (by simp [span]) (congrArg _ e)⟩
  have chain := joined_.unchanged (chains d) other (fun z m =>
    ⟨diff z m lo (by simp [span]),diff z m hi (by simp [span])⟩)
  have not_ : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  exact ⟨_,_,by rw [not_];exact out.plan.other,move (chain.embed embed),fun z m => keep z (other m)⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
