module
public import DCH.Unified.Merger.TwoPhaseEngine.ReversePath
public import DCH.Unified.Merger.TwoPhaseEngine.FrontEntry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter CutList ColumnRay DisjointCoreTwoPhase
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post
theorem reverse_retained (c : Cut) (mc : c ∈ x.cuts (!b)) :
    ∃ k ∈ data.cuts (!b), k.addr = c.addr ∧ k.left = c.left ∧ k.right = c.right := by
  have eq := post.model.retained (!b)
  rw [retainedCuts,ite_eq_right (by simp : (!b) ≠ b)] at eq
  have hit := List.mem_map_of_mem (f:=fun c : Cut => (c.addr,c.left,c.right)) mc
  rw [←eq] at hit
  simpa using hit

/-- The locator and cache proofs survive all frames which retain the exterior,
including a frame containing accumulated events and finished sites. -/
theorem front_pinned {base : Heap} (inc : CertRefine.Seed.Contains ext base) (d : Bool) :
    PinnedLane data base d := by
  refine ⟨?_,?_,?_,post.targets d⟩
  · intro pre v tail eq
    have len : pre.length < (data.lane d).length := by simp [eq]
    have at_ : (data.lane d)[pre.length] = v := by simp [eq]
    obtain ⟨_,_,⟨_,lk,_,n,p,a,_,_,o⟩,_⟩ := (post.lanes d).cells _ len
    rw [at_] at lk p o
    refine ⟨_,inc _ _ lk,?_,p,?_,o⟩
    · rw [n,eq,List.map_append,DisjointCore.next,Direct.first,front,
        List.getElem?_append_right (by simp)]
      simp [List.head?_eq_getElem?]
    rw [a,prev,eq,← List.map_take,List.take_left];rfl
  · intro v m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨_,_,_,_,lk,fields,_⟩ := (post.lanes d).cells _ hi
    exact ⟨_,inc _ _ lk,fields 0 (by decide),fields 1 (by decide),fields 2 (by decide)⟩
  intro d c m
  obtain ⟨⟨l,r⟩,a,b,br,⟨u,v,lu,lv,ua,vb⟩,row,lk,fields⟩ := post.pins d c m
  exact ⟨⟨inc _ _ l,inc _ _ r⟩,a,b,br,⟨u,v,inc _ _ lu,inc _ _ lv,ua,vb⟩,
    row,inc _ _ lk,fields⟩

theorem reverse_lane : PinnedLane data ext (!b) := front_pinned post (fun _ _ rd => rd) _

theorem reverse_path_of_front (change : PerturbedEdit I K b p xs J G flip)
    (chords : Chords x (!b)) :
    ∀ᶠ τ in levels, ∀ (base : Heap), CertRefine.Seed.Contains ext base →
      let T := ((painted τ J G).side (!b)).toFinset
      ∃ loc : Point → Loc, (∀ v ∈ data.lane (!b), loc (v.eval τ) = v) ∧
        (∀ z ∈ ClippedChain T (x.family τ (!b)), loc z ∈ data.lane (!b)) ∧
        Wing.Path true T (x.family τ (!b)) τ base loc := by
  obtain ⟨_,_,sl⟩ := post.slab
  obtain ⟨_,_,_,_,live,_,_⟩ := post.indices
  filter_upwards [sl.logical.cert,TieBookWrapper.padded sl.logical.legal K,change.geometry]
    with τ cert pad edit
  intro base inc
  rw [ticket_other edit.1 (by simp : (!b) ≠ b)]
  apply Wing.reverse_path live (cert.directions (!b)) pad.legal chords lo post.model.other
    (front_pinned post inc _) _ (reverse_retained post)
  intro v m
  obtain ⟨_,lk,ptr⟩ := (post.live _ v m).1
  exact ⟨_,inc _ _ lk,ptr⟩

end DCH.Unified.Merger.TwoPhaseEngine
