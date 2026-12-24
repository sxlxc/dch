module
public import DCH.Unified.Merger.DisjointCoreWindow.CutChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Scrubbing ArchivePath
namespace CutList

variable {h g k z : Heap} {x : Data} {r i : ℕ} {base tab : IncidentTable} {dead : Finset ℕ}
  {d : Bool} {c : Cut} {before tail : Word} {j : Fin 10} {pre post : List ℕ}

theorem cut_row (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (m : c ∈ x.cuts d) (lk : h.lookup c.addr = some (cutRow c before tail)) :
    k.lookup c.addr = some (cutRow c before tail) := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2)
  have sep := (List.nodup_append.mp nd.1).2.2
  have off (z) (n : z ∈ x.both) (j) (mj : j ∈ z.ids) :=
    nd.2.2 _ (List.mem_append_right _ ((Cut.addr_sub _).subset (inCuts m))) j (List.mem_flatMap.mpr ⟨z,n,mj⟩)
  have mem := cuts_old live.graph (inCuts m)
  refine (log.untouched live mem ?_ (fun z n _ _ _ => off z n _ (by simp [SiteData.ids]))).trans
    ((live.placed.keep _ mem ?_).trans lk)
  · induction log with
    | start => simp
    | add _ n e _ ih =>
      exact fun q => (Finset.mem_insert.mp q).elim (off _ n _ (by simp [SiteData.ids,e])) ih
  intro v mv
  have away := fun i (hit : i ∈ laneIds x) => (sep i hit _ ((Cut.addr_sub _).subset (inCuts m))).symm
  exact ⟨away _ (TaggedLane.loc_key (List.mem_toFinset.mp mv)),
    away _ (TaggedLane.cache_key (List.mem_toFinset.mp mv))⟩

theorem of_rows {xs : List ℕ} (head : ∃ row, h.lookup r = some row ∧ row j = front xs)
    (cells : ∀ l i u, xs = l ++ i::u → ∃ row, h.lookup i = some row ∧ row 2 = front u) :
    Chain h r j xs := by
  induction xs generalizing r j with
  | nil => exact head
  | cons i xs ih =>
    exact ⟨head,ih (cells [] _ _ rfl) (fun l a b e => cells (i::l) a b (by rw [e];rfl))⟩

theorem after_scrub (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    {s : Store R_win 10} (idx : ExteriorIndices x tab s k z) (d : Bool)
    {l u : List ℕ} (e : (x.cuts d).map Cut.addr = l ++ i::u) :
    ∃ row, z.lookup i = some row ∧ row 2 = front u := by
  have lt : l.length < (x.cuts d).length := by
    have len := congrArg List.length e
    simp at len;omega
  have addr : (x.cuts d)[l.length].addr = i := by
    have hit : ((x.cuts d).map Cut.addr)[l.length]? = some i := by simp [e]
    simpa [lt] using hit
  have m := List.getElem_mem lt
  have rd := cut_row live log m ((live.graph.lanes d).cut _ lt).2.2
  obtain ⟨⟨before,tail,lk,post⟩,_⟩ := idx.shortcut d _ m
  have next_ : tail = next ((x.cuts d).map Cut.addr) l.length := congrFun
    (Option.some.inj (lk.symm.trans rd)) 2
  rw [← addr]
  exact ⟨_,post,by change tail = _;simp [next_,e,next,front,List.getElem?_append_right,List.head?_eq_getElem?]⟩

theorem Chain.incoming (c : Chain h r j (pre ++ post)) :
    ∃ row, h.lookup (prior r j pre).1 = some row ∧ row (prior r j pre).2 = front post := by
  induction pre generalizing r j with
  | nil => exact c.read
  | cons _ _ ih => exact ih c.2

/-- Deleting a cut while retaining the order requires changing the incoming
link even if all of the removed cut's incident slots have been cleared. -/
theorem incoming_must_change (c : Chain h r j (pre ++ i::post))
    (out : Chain g r j (pre ++ post)) (off : i ∉ post) :
    g.lookup (prior r j pre).1 ≠ h.lookup (prior r j pre).1 := by
  obtain ⟨_,rd,old⟩ := c.incoming
  obtain ⟨_,lk,new⟩ := out.incoming
  intro eq
  obtain rfl := Option.some.inj (lk.symm.trans (eq.trans rd))
  have diff := old.symm.trans new
  cases post with
  | nil => contradiction
  | cons q qs => exact off (List.mem_cons.mpr (.inl (Word.ptr.inj diff)))

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
