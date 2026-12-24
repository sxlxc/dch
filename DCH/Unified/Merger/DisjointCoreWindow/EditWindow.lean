module
public import DCH.Unified.Merger.DisjointCoreWindow.LocalFringe
public import DCH.Unified.Merger.DisjointCoreWindow.GrowPacket
public import DCH.Unified.Merger.DisjointCoreWindow.ReanchorRoutine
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

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open SideQueue
open TieBookWrapper (winner)

variable {data : Data} {zs : List SiteData} {u' : Name} {flip : Bool}

theorem splice_old_unique {S T : Finset Point} {u v : SpliceView}
    (first : u.Valid S T) (second : v.Valid S T) : u.old = v.old := by
  by_contra ne
  have before := (second.before.vertices u.old).mpr first.old_vertex
  apply removed_absent first
  apply upperVertices_subset _
  apply (second.after.vertices u.old).mp
  simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at before
  simp only [SpliceView.newList,List.mem_append]
  tauto

theorem EditSides.pivot_eval (out : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, a.pivot.eval τ = winner τ I K p := by
  filter_upwards [out.history.2,edit.geometry] with τ model call
  obtain ⟨_,test,_⟩ := model
  obtain ⟨step,gone,_⟩ := call
  obtain ⟨other,ok,_,_,old,_⟩ := step.edit.splice_view step.legal gone
  rw [step.result] at ok
  exact test.old.symm.trans ((splice_old_unique test.valid ok).trans old)

def C_edit := max 60305 (208 + 3 * predClock polyOrient)
def C_edit_space : ℕ := 13

/-- The routed queue still owns its suspended splitters. The lifted
geometric facts refer to the same pivot and the same surviving families. -/
structure EditWindow (r : ℕ) (I J : Inputs) (K G : Finset Point)
    (b flip : Bool) (p : Point) (xs : List Point) (u u' : Name) (f : Heap) (x data : Data)
    (a : Anchors) (lo hi : Loc) (zs : List SiteData) (v t : Store R_win 10) : Prop where
  edit : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v t
  routed : RoutedEdit r I J K G b flip p xs u u' f x data a lo hi zs v t
  cache : ∀ d, ∀ c ∈ data.cuts d, Readable flip a t.heap c.left ∧ Readable flip a t.heap c.right
  accounted : ∀ i ∈ kept flip x a, ∃ c ∈ data.cuts b, i = c.left.cache ∨ i = c.right.cache
  size : (side zs false).length + (side zs true).length ≤ 32
  balance : archiveReserve (data.archive false) + archiveReserve (data.archive true) +
    archiveReserve (side zs false) + archiveReserve (side zs true) = x.reserve
  geometry : ∀ᶠ τ in levels, ∃ view, view.old = winner τ I K p ∧
    view.fresh = (packet flip b xs).map (TaggedPoint.eval τ) ∧
    FringeFacts ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
      ((painted τ J G).side b).toFinset (data.family τ b) (data.family τ (!b)) view
      (lo.eval τ) (hi.eval τ) (restrictOwners (data.family τ b) (owners x τ lo a.pivot hi view))

theorem editWindow_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t v x data a lo hi zs u', (editSidesRoutine flip).Runs s t
      (C_edit * (1+xs.length)) (C_core * volume I + C_edit_space*(1+xs.length) + f.keys.card) ∧
      EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v t := by
  obtain ⟨t,v,x,data,a,lo,hi,zs,u',go,out⟩ := editSidesRoutine_runs rep fixed edit part cur root input
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  obtain ⟨cache,acc⟩ := out.definitions edit
  refine ⟨t,v,x,data,a,lo,hi,zs,u',go.mono ?_ ?_,out,out.routed,cache,acc,route.small,?_,?_⟩
  · rw [Nat.mul_add C_edit,Nat.mul_one,Nat.mul_comm xs.length]
    exact Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_right _ (le_max_right ..))
  · rw [C_edit_space,Nat.mul_add];omega
  · rw [out.routed.archives,out.routed.archives];exact route.reserve
  filter_upwards [out.fringeFacts edit,out.pivot_eval edit] with τ facts eq
  obtain ⟨view,old,rest⟩ := facts
  exact ⟨view,old.trans eq,rest⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
