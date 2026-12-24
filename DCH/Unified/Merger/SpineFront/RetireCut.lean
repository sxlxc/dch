module
public import DCH.Unified.Merger.SpineFront.ReleaseGate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {state : ArchivePath.State} {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f state owned ext x a lo hi rows l r)

open Release

def DroppedCut (root : ℕ) (x : Data) (b : Bool) (gone : Finset Cut) (g k : Heap) :=
  (gone = ∅ ∧ k = g) ∨ ∃ c pre tail, x.cuts b = pre ++ c :: tail ∧ gone = {c} ∧
    k = CutList.drop g root b pre c tail

structure CutStep (root : ℕ) (x : Data) (b : Bool) (gone : Finset Cut)
    (s t : Machine) (owned ext k f : Heap) : Prop where
  split : Split t.heap owned (k ∪ f)
  apart : k.Disjoint f
  change : DroppedCut root x b gone ext k
  keys : t.heap.keys = s.heap.keys \ gone.biUnion (fun c => c.ids.toFinset)
  size : t.size + 3 * gone.card = s.size
  keep : ∀ i, i ≠ 0 → safe i → t.reg i = s.reg i

include post
theorem PostSlab.retireCut {pkt : Word} {g : Heap} (part : Split s.heap owned (g ∪ f))
    (apart : g.Disjoint f)
    (rootRow : g.lookup root = ext.lookup root)
    (cutRows : ∀ i ∈ cutKeys x, g.lookup i = ext.lookup i)
    (top : s.reg 31 = .ptr root) (cand : Candidates (bank s) x lo a.pivot hi pkt)
    (dead : packetAlive x b a flip xs = false) :
    ∃ t k, takeCenter.Runs s t 33 s.size ∧
      CutStep root x b (obsolete x b a lo hi flip xs) s t owned g k f := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  by_cases yes : Needed a lo hi (packetAlive x b a flip xs)
  case neg =>
    have nil : obsolete x b a lo hi flip xs = ∅ := by
      ext; simp [obsolete,removal,yes]
    rw [nil]
    exact ⟨_,_,center_no cand (dead ▸ yes),part,apart,.inl ⟨rfl,rfl⟩,
      by simp [Store.put],by simp [Store.size,Store.put],fun i ne _ => Function.update_of_ne ne ..⟩
  obtain ⟨pre,tail,span⟩ := post.near.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  obtain ⟨i,eq⟩ := Option.ne_none_iff_exists'.mp yes.1
  have m := live.graph.shortcut a.pivot (inAll mp) i eq
  rw [lane_side live.graph mp] at m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  obtain ⟨l₀,r₀,cut⟩ := List.append_of_mem mc
  have gone : obsolete x b a lo hi flip xs = {c} := by
    ext z
    simp only [obsolete,removal,Finset.mem_filter,List.mem_toFinset,eq,Option.some.injEq,
      Finset.mem_singleton]
    exact ⟨fun h => cut_addr_inj live.graph h.1 mc h.2.1.symm,by rintro rfl;exact ⟨mc,rfl,yes⟩⟩
  have arg : (s.put 0 .nil).reg 132 = .ptr c.addr := cand.center.trans (by rw [eq];rfl)
  obtain ⟨t,go,split,sep,keys,sz,save⟩ := post.release (s:=s.put 0 .nil) part apart rootRow cutRows cut top arg
  rw [gone]
  refine ⟨_,_,center_yes cand (dead ▸ yes) go,split,sep,.inr ⟨_,_,_,cut,rfl,rfl⟩,?_,?_,?_⟩
  · rw [keys];ext;simp [Cut.eraseKeys,Cut.ids];tauto
  · rw [Finset.card_singleton];exact sz
  exact fun j ne hj => (save j hj).trans (Function.update_of_ne ne ..)

omit post in
theorem CutStep.released {gone : Finset Cut} {k : Heap} {t : Machine}
    (step : CutStep root x b gone s t owned ext k f) :
    ∀ c ∈ gone, ∀ i ∈ c.ids, i ∉ t.heap := by
  intro c mc i mi
  rw [←Finmap.mem_keys,step.keys,Finset.mem_sdiff]
  exact fun bad => bad.2 (Finset.mem_biUnion.mpr ⟨c,mc,List.mem_toFinset.mpr mi⟩)

end DCH.Unified.Merger.SpineFront
