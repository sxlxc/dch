module

public import DCH.FingerTree.SearchExecution
public import DCH.FingerTree.BulkLayout
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Materialize the static level-linked tree as a finite heap of at most 2n
nine-field records. On any strictly ordered real input the compiled search
returns the record of the specified leaf. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.SearchMachine
open PointerMachine Bulk
variable {n : ℕ}

def addressEquiv (n : ℕ) :
    ((d : Fin (n.log2+1)) × Fin (count n d.val)) ≃ Address n where
  toFun x := ⟨x.1.val,by have := x.1.isLt; omega,x.2⟩
  invFun a := ⟨⟨a.level,by have := a.bound; omega⟩,a.index⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance bulkFinite (n : ℕ) : Fintype (Address n) := Fintype.ofEquiv _ (addressEquiv n)

theorem levels_le (n h : ℕ) : ∑ d : Fin h, count n d.val ≤ 2*n := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    have shift (i : Fin h) : count n i.succ.val = count (n/2) i.val := by
      simp [count,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]
    rw [Fin.sum_univ_succ]
    simp only [shift]
    have := ih (n/2)
    simp [count] at *
    omega

theorem records_le (n : ℕ) : Fintype.card (Address n) ≤ 2*n := by
  rw [← Fintype.card_congr (addressEquiv n),Fintype.card_sigma]
  simpa using levels_le n (n.log2+1)

def pointer (a : Address n) : ℕ := (Fintype.equivFin (Address n) a).val

theorem pointer_injective (n : ℕ) : Function.Injective (pointer (n := n)) :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

/-- The list of addresses is used by the static serializer. Each record
contains actual leaf bounds and neighboring record pointers. -/
def writeRecords {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) : List ι → Mem
  | [] => ∅
  | a::rest => (writeRecords t addr rest).insert (addr a) (record t addr a)

theorem storedRecord {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) (inj : Function.Injective addr)
    (xs : List ι) (a : ι) (mem : a ∈ xs) :
    (writeRecords t addr xs).lookup (addr a) = some (record t addr a) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : a = x
    · subst a; simp [writeRecords]
    · rw [writeRecords,Finmap.lookup_insert_of_ne _ (fun e => h (inj e))]
      exact ih (List.mem_cons.mp mem |>.resolve_left h)

theorem write_size {ι : Type*} (t : Links ι ℝ) (addr : ι → ℕ) (xs : List ι) :
    (writeRecords t addr xs).keys.card ≤ xs.length := by
  induction xs with
  | nil => simp [writeRecords]
  | cons a xs ih =>
    let mem := writeRecords t addr xs
    have keys : (mem.insert (addr a) (record t addr a)).keys = insert (addr a) mem.keys := by
      ext i; simp [Finmap.mem_keys]
    change (mem.insert _ _).keys.card ≤ xs.length+1
    rw [keys]
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ih)

def orderedLinks (key : Fin n → ℝ) : Links (Address n) ℝ :=
  ⟨fun a => key ⟨a.start,a.ends.1.trans_le a.ends.2⟩,
   fun a => key ⟨a.stop-1,by have := a.ends; omega⟩,parent,left,right,children⟩

def orderedLayout (key : Fin n → ℝ) (hn : 0 < n) : Layout (orderedLinks key) :=
  {layout n hn with}

theorem ordered_key (key : Fin n → ℝ) (sorted : StrictMono key) (y : Fin n) :
    (orderedLayout key (by have := y.isLt; omega)).Key (key y) y.val := by
  constructor
  · exact y.isLt
  · intro u
    exact sorted.lt_iff_lt
  · intro u
    change key _ < key y ↔ u.stop ≤ y.val
    rw [sorted.lt_iff_lt]
    change u.stop-1 < y.val ↔ _
    have := u.ends.1
    omega

def staticHeap (key : Fin n → ℝ) : Mem :=
  writeRecords (orderedLinks key) pointer Finset.univ.toList

theorem static_stored (key : Fin n → ℝ) : Stored (orderedLinks key) pointer (staticHeap key) :=
  fun a => storedRecord _ _ (pointer_injective n) _ a (by simp)

theorem static_space (key : Fin n → ℝ) : (staticHeap key).keys.card ≤ 2*n := by
  exact (write_size (orderedLinks key) pointer Finset.univ.toList).trans (by simpa using records_le n)

def leaf (i : Fin n) : Address n := ⟨0,Nat.zero_le _,⟨i.val,by simp [count]⟩⟩

def endpoints (x : Fin n) : Links.Fingers (Address n) :=
  ⟨leaf x,leaf ⟨0,by have := x.isLt; omega⟩,leaf ⟨n-1,by have := x.isLt; omega⟩⟩

theorem aligned (key : Fin n → ℝ) (x : Fin n) :
    Links.Aligned (orderedLinks key) (orderedLayout key (by have := x.isLt; omega)) (endpoints x) x.val 0 := by
  have covers (i : Fin n) : (orderedLayout key (by have := x.isLt; omega)).Covers (leaf i) i.val := by
    have width := (layout n (by have := x.isLt; omega)).leafWidth (leaf i) rfl
    change (leaf i).stop = (leaf i).start+1 at width
    change (leaf i).start ≤ i.val ∧ i.val < (leaf i).stop
    have eq : (leaf i).start = i.val := by simp [leaf,Address.start]
    rw [width,eq]
    omega
  exact ⟨covers _,covers _,covers _,rfl,rfl,rfl⟩

def initial (key : Fin n → ℝ) (x y : Fin n) (i : Fin 10) : Word :=
  let f := endpoints x
  match i.val with
  | 0 => .ptr (pointer f.finger)
  | 1 => .ptr (pointer f.left)
  | 2 => .ptr (pointer f.right)
  | 4 => .scalar (key y)
  | _ => .nil

/-- A concrete input, including its heap and all three initial finger pointers,
for every nonempty strictly ordered sequence. Finite ordinal arithmetic only
occurs in building the reference heap, outside the machine search. -/
theorem static_search (key : Fin n → ℝ) (sorted : StrictMono key) (x y : Fin n) :
    let mem := staticHeap key
    ∃ fin, ∃ c : machine.Call (state 0 (initial key x y) mem) (state 5 fin mem),
      fin 3 = .ptr (pointer (leaf y)) ∧ c.time ≤ 68*(Links.distance n x.val y.val).log2+136 ∧
      ∀ s ∈ c.states, s.heap.keys.card ≤ 2*n := by
  let reg := initial key x y
  obtain ⟨u,fin,c,i,h,p,ht,hs⟩ := search_call (static_stored key) (ordered_key key sorted y) (aligned key x)
    reg ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  have eq : u = leaf y := by
    obtain ⟨d,hd,j⟩ := u
    change d = 0 at h
    subst d
    have jval : j.val = y.val := by simpa [orderedLayout,layout,Address.start] using i
    congr 1
    exact Fin.ext jval
  exact ⟨fin,c,eq ▸ p,ht,fun s hmem => (hs s hmem) ▸ static_space key⟩

end DCH.FingerTree.SearchMachine
