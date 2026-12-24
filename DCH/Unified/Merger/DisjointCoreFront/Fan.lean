module
public import DCH.Unified.Merger.DisjointCoreFront.Rewire
public import DCH.Unified.Merger.DisjointCoreFront.Writes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)

/-- Every node other than the pivot has one directed jump to it. -/
def fan (pivot i : ℕ) (d : Bool) : Option ℕ :=
  if (if d then i < pivot else pivot < i) then some pivot else none

variable {x : Data} {b : Bool} {h : Heap} {r k : ℕ}

theorem fan_layout (g : Graph x r h) (hk : k < (path x b).length) :
    Layout (addr x b) (path x b) (fan k) := by
  have old : Index x b (x.jump b) h := (g.lanes b).tagged
  refine ⟨old.injective,old.prev_eq,old.next_eq,?_⟩
  intro i _ d j eq
  cases d <;> simp [fan] at eq ⊢ <;> grind

def survivors (x : Data) (b : Bool) (k : ℕ) :=
  (Finset.range (path x b).length |>.erase k).image (addr x b)

theorem survivors_size (g : Graph x r h) (hk : k < (path x b).length) :
    (survivors x b k).card + 1 = (x.lane b).length := by
  have old : Index x b (x.jump b) h := (g.lanes b).tagged
  rw [survivors,Finset.card_image_of_injOn,Finset.card_erase_add_one (Finset.mem_range.mpr hk),
    Finset.card_range]
  · simp [path,model]
  intro i hi j hj e
  exact old.injective i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) j
    (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) e

theorem fan_hit (live : Index x b (fan k) h) {m : ℕ} (hm : m ∈ survivors x b k) :
    ∃ row, h.lookup m = some row ∧ ∃ d, row (bypassField d) = .ptr (addr x b k) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨ne,lt⟩ := Finset.mem_erase.mp hi
  refine ⟨_,live.nodeRow i (Finset.mem_range.mp lt),?_⟩
  rcases lt_or_gt_of_ne ne with left|right
  · exact ⟨true,by simp +decide [bypassField,taggedRow,ptrRow,fan,left,linkWord]⟩
  exact ⟨false,by simp +decide [bypassField,taggedRow,ptrRow,fan,right,linkWord]⟩

theorem bypass_destination {a tag A} (live : PtrChainTagged h a tag A) {m dest : ℕ}
    (hm : m ∈ chainKeys a A.length) {row} (lk : h.lookup m = some row)
    {d : Bool} (hit : row (bypassField d) = .ptr dest) : dest ∈ chainKeys a A.length := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
  have lt := Finset.mem_range.mp hi
  obtain rfl := Option.some.inj (lk.symm.trans (live.nodeRow i lt))
  have eq : linkWord a (A.jump i d) = .ptr dest := by cases d <;> exact hit
  cases e : A.jump i d with
  | none => simp [e,linkWord] at eq
  | some j =>
    rw [e,linkWord] at eq
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (live.directed i lt d j e).1,Word.ptr.inj eq⟩

/-- An exact tagged splice with an empty patch must change every surviving
row. This bound allows arbitrary new jumps and arbitrary scratch allocation. -/
theorem fan_delete_steps {R : ℕ} {P : Routine R 10} {s t : Store R 10} {w peak : ℕ}
    (run : P.Runs s t w peak) (live : Index x b (fan k) s.heap)
    {a tag A} (out : PtrChainTagged t.heap a tag A)
    (kept : survivors x b k ⊆ chainKeys a A.length)
    (removed : addr x b k ∉ chainKeys a A.length) : (survivors x b k).card ≤ w := by
  apply changed_rows_le run
  intro i m same
  obtain ⟨_,lk,_,hit⟩ := fan_hit live m
  exact removed (bypass_destination out (kept m) (same.trans lk) hit)

end DCH.Unified.Merger.DisjointCoreFront
