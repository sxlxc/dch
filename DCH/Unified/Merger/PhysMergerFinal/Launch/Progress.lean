module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Trail
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

def live (w : Work root I J K G u b flip p xs h f src out) (n : ℕ) (post : List SiteData) :=
  w.sites.take n ++ post

structure Progress (a : Enclosed w t) (n : ℕ) (r : Report) (post : List SiteData) : Prop where
  book : Snapshot w t r
  work : Working w r.heap (live w n post)
  frame : Frame w t r.heap (live w n post)
  pending : ∀ y ∈ w.sites.take n, Original a r.heap y
  done : Trail a r.heap (w.sites.drop n) post

theorem All.start (a : Enclosed w t) (good : All w t r) : Progress a 24 r [] := by
  have hp : r.heap = t.heap := by
    have eq := congrArg Store.heap good.1.start
    exact eq
  have same : live w 24 [] = w.sites := by simp [live,List.take_of_length_le w.small]
  refine ⟨good.snapshot,?_,?_,?_,?_⟩
  · rw [same,hp]; exact Working.start a
  · rw [same,hp]; exact ⟨rfl,fun _ _ _ h => h⟩
  · rw [hp]; exact fun _ _ => ⟨fun m => a.stationary m,fun m => a.reverse m⟩
  rw [List.drop_eq_nil_of_le w.small]
  exact .empty

theorem Progress.replace (current : Progress a n r post) (snap : Snapshot w t d)
    (same : d.heap = r.heap) : Progress a n d post :=
  ⟨snap,by rw [same];exact current.work,by rw [same];exact current.frame,
    by rw [same];exact current.pending,by rw [same];exact current.done⟩

theorem Progress.pad (current : Progress a (n+1) r post)
    (empty : w.sites[n]? = none) : post = [] := by
  have bound := current.done.short
  rw [List.drop_eq_nil_of_le (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp empty))] at bound
  simpa using bound

theorem Progress.head (current : Progress a (n+1) r post) :
    front ((live w (n+1) post).map SiteData.addr) = front w.addresses := by
  by_cases empty : w.sites = []
  · have no := current.pad (by simp [empty])
    rw [live,Work.addresses,no,empty]; rfl
  unfold live Work.addresses
  generalize w.sites = queue at *
  cases queue with
  | nil => contradiction
  | cons => rfl

theorem expose (entry : w.sites[n]? = some z) :
    w.sites.take (n+1) = w.sites.take n ++ [z] ∧
    w.sites.drop n = z::w.sites.drop (n+1) ∧
    (w.sites.take n).length = n := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp entry
  exact ⟨List.take_succ_eq_append_getElem lt,List.drop_eq_getElem_cons lt,
    by rw [List.length_take,min_eq_left lt.le]⟩

theorem current_rows (entry : w.sites[n]? = some z) :
    live w (n+1) post = w.sites.take n ++ z::post := by
  rw [live,(expose entry).1,List.append_assoc,List.singleton_append]

theorem Progress.index (current : Progress a (n+1) r post) :
    (live w (n+1) post)[n]? = w.sites[n]? := by
  cases entry : w.sites[n]? with
  | none => rw [live,current.pad entry,List.append_nil,List.take_of_length_le
      (Nat.le_succ_of_le (List.getElem?_eq_none_iff.mp entry)),entry]
  | some z =>
    rw [current_rows entry,List.getElem?_append_right (expose entry).2.2.le,
      (expose entry).2.2,Nat.sub_self]
    rfl

theorem Progress.skip (current : Progress a (n+1) r post)
    (null : Seek.target b w.sites[n]? = .nil) :
    ∃ after_, Progress a n r after_ ∧ live w n after_ = live w (n+1) post := by
  have earlier : ∀ y ∈ w.sites.take n, Original a r.heap y := by
    intro y m; apply current.pending
    rw [List.take_add_one];exact List.mem_append_left _ m
  cases entry : w.sites[n]? with
  | none =>
    have le := List.getElem?_eq_none_iff.mp entry
    have same : live w n post = live w (n+1) post := by
      rw [live,live,List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le)]
    refine ⟨post,⟨current.book,same.symm ▸ current.work,same.symm ▸ current.frame,earlier,?_⟩,same⟩
    rw [List.drop_eq_nil_of_le le,current.pad entry]
    exact .empty
  | some z =>
    have rev : z ∈ stream true w.hist := by
      have mz := List.mem_of_getElem? entry
      rcases List.mem_append.mp ((collect w.hist).subset mz) with hit|hit
      · rw [entry,Seek.target,ite_eq_left ((a.seek_matches mz).mpr hit)] at null
        contradiction
      exact hit
    obtain ⟨before,start,_⟩ := expose entry
    obtain ⟨own,closed⟩ := (current.pending z (by simp [before])).2 rev
    have same : live w n (z::post) = live w (n+1) post := (current_rows entry).symm
    refine ⟨z::post,⟨current.book,same.symm ▸ current.work,same.symm ▸ current.frame,earlier,?_⟩,same⟩
    rw [start]
    exact .reverse rev own closed current.done

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
