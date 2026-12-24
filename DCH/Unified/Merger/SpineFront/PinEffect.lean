module
public import DCH.Unified.Merger.SpineFront.Signals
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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {c : Cut} {d : Bool} {i : ℕ} {q : Row}

def fallback (pivot alt v : Loc) := if v = pivot then alt else v

theorem read_update (lk : h.lookup i = some q) (o : Option ℕ) (j : Fin 10) (w : Word) :
    ∃ z, (updField h o j w).lookup i = some z ∧
      ∀ k, z k = if o = some i ∧ k = j then w else q k := by
  by_cases e : o = some i
  · subst o
    exact ⟨_,updField_lookup_self _ _ lk,by simp [Function.update_apply]⟩
  exact ⟨_,(updField_lookup_ne _ _ e).trans lk,by simp [e]⟩

theorem retarget_read (lk : h.lookup i = some q) (lo pivot hi west east : Loc) :
    ∃ z, (retarget h lo pivot hi west.cache east.cache).lookup i = some z ∧
      z 0 = q 0 ∧ z 1 = q 1 ∧ z 6 = q 6 ∧
      z 8 = (if pivot.shortcut ≠ some i ∧ hi.shortcut = some i then .ptr west.cache else q 8) ∧
      z 9 = (if pivot.shortcut ≠ some i ∧ lo.shortcut = some i then .ptr east.cache else q 9) := by
  obtain ⟨_,rd,v⟩ := read_update lk (guardTarget pivot hi) 8 (.ptr west.cache)
  obtain ⟨_,out,w⟩ := read_update rd (guardTarget pivot lo) 9 (.ptr east.cache)
  exact ⟨_,out,by simp +decide [w,v,guardTarget_eq_some]⟩

include post
theorem PostSlab.repointed (mc : c ∈ x.cuts d) (west east : Loc) :
    let g := retarget ext lo a.pivot hi west.cache east.cache
    Definitions g c ∧ ∃ v w, Bracket (x.lane d) c v w ∧
      ∃ row, g.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧ row 1 = .ptr c.right.cache ∧
        row 8 = .ptr (fallback a.pivot west v).cache ∧ row 9 = .ptr (fallback a.pivot east w).cache := by
  obtain ⟨v,w,br,q,lk,v8,w9⟩ := post.exterior.cuts d c mc
  obtain ⟨⟨left,right⟩,row,rd,l0,r1⟩ := post.definitions mc
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  obtain ⟨_,out,j,k,_,one,two⟩ := retarget_read lk lo a.pivot hi west east
  have signal := post.signal mc br
  refine ⟨?_,v,w,br,_,out,j.trans l0,k.trans r1,?_,?_⟩
  · have keep {y : Loc} (read : ext.lookup y.cache = some (cutPointRow y.point)) :
        (retarget ext lo a.pivot hi west.cache east.cache).lookup y.cache =
          some (cutPointRow y.point) := by
      have miss {z : Loc} (mz : z ∈ x.lane b) : z.shortcut ≠ some y.cache := by
        intro hit
        obtain ⟨_,lk',_,ptr⟩ := post.cut_access mz hit
        obtain rfl := Option.some.inj (lk'.symm.trans read)
        exact Cut.no_ptr ptr
      obtain ⟨_,_,span⟩ := post.near.span
      rw [retarget,
        updField_lookup_ne _ _ (fun e => miss (by simp [span] : lo ∈ x.lane b) (guardTarget_eq_some.mp e).2),
        updField_lookup_ne _ _ (fun e => miss (by simp [span] : hi ∈ x.lane b) (guardTarget_eq_some.mp e).2),
        read]
    exact ⟨keep left,keep right⟩
  · simp only [one,←signal.1,v8];unfold fallback;split <;> rfl
  simp only [two,←signal.2,w9];unfold fallback;split <;> rfl

end DCH.Unified.Merger.SpineFront
