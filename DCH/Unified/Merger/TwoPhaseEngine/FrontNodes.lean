module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontEntry
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp Filter CertRefine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post
theorem front_nodes (d : Bool) : Second.NodeRows data ext d := by
  intro v m
  obtain ⟨_,lk,_,_,ptr⟩ := post.nodes d v m
  exact ⟨_,lk,ptr⟩

theorem front_nodes_frame (d : Bool) {base : Heap} (keep : Seed.Contains (ext ∪ f) base) :
    Second.NodeRows data base d := by
  apply Second.Pinned.Nodes.mono (front_nodes post d)
  exact fun _ _ rd => keep _ _ (TieBookWrapper.leftRead rd)

theorem front_addr_injective (d : Bool) {v w : Loc} (mv : v ∈ data.lane d)
    (mw : w ∈ data.lane d) (eq : v.addr = w.addr) : v = w := by
  obtain ⟨_,lk,node⟩ := front_nodes post d v mv
  obtain ⟨_,rd,ptr⟩ := front_nodes post d w mw
  rw [eq] at lk
  cases Option.some.inj (lk.symm.trans rd)
  exact List.inj_on_of_nodup_map (post.tagged d).nd mv mw (Word.ptr.inj (node.symm.trans ptr))

end DCH.Unified.Merger.TwoPhaseEngine
