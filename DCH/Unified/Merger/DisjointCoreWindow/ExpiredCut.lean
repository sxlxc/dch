module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

namespace CutList
variable {x : Data} {r : ℕ} {h g : Heap} {d : Bool} {J : Inputs} {t : Params}
  {v p : Loc} {view : SpliceView} {U : Finset Point} {c : Cut} {k : Shortcut}

/-- A retired cut has no strict owner among old locators which occur on
the new upper chain. This also covers both surviving guards. -/
theorem surviving_unlinked (dir : Direction t J x d)
    (mc : c ∈ expired x t d U) (mv : v ∈ x.lane d) (new_ : v.eval t ∈ upperVertices U) :
    v.shortcut ≠ some c.addr := by
  obtain ⟨mem,k,ev,off⟩ := Finset.mem_filter.mp mc
  intro owner
  obtain ⟨_,eq,above⟩ := (dir.owners v mv c (List.mem_toFinset.mp mem)).mp owner
  obtain rfl := Option.some.inj (eq.symm.trans ev)
  exact off ⟨_,new_,above⟩

theorem Chain.contains_next {xs : List ℕ} {j : Fin 10} {i z : ℕ} {row : Row}
    (chain : Chain h r j xs) (m : z ∈ xs) (rd : h.lookup z = some row)
    (link : row 2 = .ptr i) : i ∈ xs := by
  induction xs generalizing r j with
  | nil => simp at m
  | cons a xs ih =>
    rcases List.mem_cons.mp m with rfl|tail
    · obtain ⟨_,lk,eq⟩ := chain.2.read
      obtain rfl := Option.some.inj (lk.symm.trans rd)
      have same := link.symm.trans eq
      cases xs with
      | nil => contradiction
      | cons => exact .tail _ (List.mem_cons.mpr (.inl (Word.ptr.inj same)))
    exact .tail _ (ih chain.2 tail)

theorem incoming_even_if_reordered {xs ys : List ℕ} {j : Fin 10} {i z : ℕ} {row : Row}
    (prior : h.lookup z = some row) (link : row 2 = .ptr i)
    (old : z ∈ xs) (ne : z ≠ i) (next : Chain g r j ys) (survive : ys.Perm (xs.erase i))
    (nd : xs.Nodup) : g.lookup z ≠ h.lookup z := by
  intro eq
  have m := survive.mem_iff.mpr ((List.mem_erase_of_ne ne).mpr old)
  exact nd.not_mem_erase (survive.subset (next.contains_next m (eq.trans prior) link))

end CutList

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem CleanSplice.expired_cut
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi s)
    {params : Params} {B : Inputs} {U : Finset Point} {view : SpliceView}
    (dir : Direction params B x b) (old : view.old = a.pivot.eval params)
    (edit : view.Valid (B.side b).toFinset U) {c : Cut}
    (gone : c ∈ CutList.expired x params b U) :
    a.pivot.shortcut = some c.addr ∧ s.reg (win 46) = .ptr c.addr ∧
      (scrubCut s c).hitSites = noHits ∧
      ∃ pre post, (x.cuts b).map Cut.addr = pre ++ c.addr :: post := by
  obtain ⟨mem,k,ev,off⟩ := Finset.mem_filter.mp gone
  have mc := List.mem_toFinset.mp mem
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨_,_,span,_⟩ := out.plan.current
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have owner := ((CutList.expires_iff dir mp old edit mc ev).mp off).1
  have linked := (linked_iff (v:=a.pivot) live.graph (by rw [out.plan.side];exact mc)).mpr owner
  refine ⟨owner,by rw [out.candidates.2.2.1,owner];rfl,?_,List.append_of_mem (List.mem_map_of_mem mc)⟩
  funext j
  change omitSite s (c.hitSites j) = none
  cases eq : c.hitSites j with
  | none => rfl
  | some i =>
    have hit := (live.hits.shortcut b c mc).mem_iff.mp
      (List.mem_filterMap.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,eq⟩)
    have sel : selected s i := (out.selection _).mpr
      (.inr (.inr (.inl (.inr (.inr ⟨c,linked,by rw [out.plan.side];exact hit⟩)))))
    simp [omitSite,sel]

end DCH.Unified.Merger.DisjointCoreWindow
