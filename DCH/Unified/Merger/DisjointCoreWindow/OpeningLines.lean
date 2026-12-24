module
public import DCH.Unified.Merger.DisjointCoreWindow.FrontSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {x : Data} {z y : SiteData} {h g k f : Heap}
  {zs ys : List SiteData} {a b : Finset ℕ} {d : Bool} {m n : ℕ} {table : ℕ → Cursor.Ends}

def lines (z : SiteData) := (z.lo.line.map Line.addr).toList ++ (z.hi.line.map Line.addr).toList

theorem line_mem {l : Line} (hit : l ∈ z.lo.line ∨ l ∈ z.hi.line) : l.addr ∈ lines z := by
  rcases hit with left|right
  · change z.lo.line = some l at left
    simp [lines,left]
  change z.hi.line = some l at right
  simp [lines,right]

theorem line_id {i} (hit : i ∈ lines z) : i ∈ z.ids := by
  rw [lines,List.mem_append] at hit
  exact List.mem_append_left _ (List.mem_append_left _
    (hit.elim (fun m => List.mem_append_left _ (List.mem_append_right _ m)) (List.mem_append_right _)))

theorem line_off (nd : (zs.flatMap SiteData.ids).Nodup) (mz : z ∈ zs) {i} (hit : i ∈ lines z) :
    i ∉ zs.flatMap keys := by
  induction zs with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨one,tail,sep⟩ := List.nodup_append.mp nd
    rw [List.flatMap_cons,List.mem_append,not_or]
    rcases List.mem_cons.mp mz with rfl|mem
    · refine ⟨?_,fun m => sep _ (line_id hit) _ ((Cursor.subkeys _).subset m) rfl⟩
      have l := (List.nodup_append.mp (List.nodup_append.mp one).1).1
      rw [List.append_assoc] at l
      exact fun m => (List.nodup_append.mp l).2.2 _ m _ hit rfl
    exact ⟨fun m => sep _ (key_id m) _ (List.mem_flatMap.mpr ⟨_,mem,line_id hit⟩) rfl,
      ih tail mem⟩

theorem Placed.tree {w e} (row : Placed h y w e) (nd : y.ids.Nodup)
    (cl : y.closed = true → ∃ c, fastSplitter.closed y.handle y.entries c y.splitterPhi y.storage) :
    ∃ rest, Split h y.storage rest ∧
      (∀ i ∉ y.storage.keys, rest.lookup i = h.lookup i) ∧
      ∃ p q, rest.lookup y.addr = some (siteRow y p q e.head e.tail w) ∧
        if y.closed then ∃ c, fastSplitter.closed y.handle y.entries c y.splitterPhi y.storage
        else ∃ n, Rep y.handle p q y.entries n y.storage ∧
          y.splitterPhi = fastSplitter.openPhi y.entries n := by
  obtain ⟨rest,part,away⟩ := separate row.stored
  obtain ⟨p,q,rd,rep⟩ := row.rows
  have off : y.addr ∉ y.storage.keys := fun m => (List.nodup_append.mp nd).2.2 _
    (by simp) _ (Finset.mem_toList.mpr m) rfl
  refine ⟨rest,part,away,p,q,(away _ off).trans rd.site,?_⟩
  split
  · exact cl (by assumption)
  simp only [Represents,‹¬ y.closed = true›] at rep
  exact rep

end DCH.Unified.Merger.DisjointCoreWindow.Opening
