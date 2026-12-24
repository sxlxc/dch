module
public import DCH.Unified.Merger.SpineBack.OwnerAdvance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Cross ArchivePath Extract
open DisjointCoreFront (owners)

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}


theorem unique (live : LiveGraph x r base g tab) : (addresses x).Nodup := by
  have nd := (of_log live .start).unique
  rw [both_eq] at nd
  exact (spine_scan x).unique nd

theorem beforeStop {i : ℕ} {l a b : List ℕ} (nd : (l ++ i :: (a ++ b)).Nodup) :
    Word.ptr i ≠ front b := by
  have off := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  cases b with
  | nil => simp [front,optPtr]
  | cons j js =>
    intro e
    have eq : i = j := Word.ptr.inj e
    exact off (List.mem_append_right _ (eq.symm ▸ List.mem_cons_self))

def ownerCode : Code := repeatWhileNeq 1 0 8 (Touch.advance.toRoutine 8)
def ownerArgs (w : Slice SiteData) : Fin 16 → Word :=
  ![ptr w.post,ptr (w.mid ++ w.post),.nil,.scalar 0,.nil,.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

/-- A local writer replaces both ports of a crossing from its neighboring headers. -/
def OwnerFrame (x : Data) (tab : IncidentTable) (h : Heap) (zs : List SiteData) :=
  ∀ o ∈ owners x, ∀ high, (∀ z ∈ zs, target tab high z ≠ some o.addr) →
    (∀ z ∈ zs, target tab (!high) z ≠ some o.addr) →
    ∃ row, h.lookup o.addr = some row ∧ row (field high) = pick tab high o.addr .nil (spine x)

theorem pickHit {zs : List SiteData} {i : ℕ} {high : Bool} (a b : Word)
    (hit : ∃ z ∈ zs, target tab high z = some i) :
    pick tab high i a zs = pick tab high i b zs := by
  obtain ⟨z,m,e⟩ := hit
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  simp [pick,List.foldl_append,e]

end DCH.Unified.Merger.SpineBack
