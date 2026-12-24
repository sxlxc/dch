module

public import DCH.Merger.Machine.SourceRows
import Mathlib.Tactic

/-! Updating the two source arcs immediately adjacent to a public replacement.
A list header retains both extrema, including the empty-source transition. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code FingerTree.Code.Flow

def ptr (a : Option ℕ) := (a.map Word.ptr).getD .nil

def setField (h : Storage) (a : ℕ) (j : Fin 9) (w : Word) : Storage :=
  match h.lookup a with | none => h | some row => h.insert a (Function.update row j w)

theorem set_keys (h : Storage) (a : ℕ) (j : Fin 9) (w : Word) : (setField h a j w).keys=h.keys := by
  unfold setField; split
  · rfl
  · rename_i row eq
    rw [insertKeys,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some eq)]

theorem set_read {h : Storage} {a : ℕ} {j : Fin 9} {w : Word} (live : a∈h.keys) (b : ℕ) (f : Fin 9) :
    FingerTree.Code.read (setField h a j w) b f=if b=a ∧ f=j then some w else FingerTree.Code.read h b f := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  by_cases e : b=a
  · subst b; by_cases eq : f=j <;> simp [setField,FingerTree.Code.read,lk,Function.update,eq]
  · simp [setField,FingerTree.Code.read,lk,Finmap.lookup_insert_of_ne,e]

def blocks (b : Fin 10) : Block (Fin 10) :=
  match b.val with
  | 0 => ⟨[],.equal 5 2 2 1⟩
  | 1 => ⟨[.put ⟨1,1,4⟩,.copy 5 7],.go 3⟩
  | 2 => ⟨[.copy 4 7],.go 3⟩
  | 3 => ⟨[],.equal 3 2 4 5⟩
  | 4 => ⟨[.put ⟨9,1,7⟩],.go 6⟩
  | 5 => ⟨[.put ⟨3,1,7⟩],.go 6⟩
  | 6 => ⟨[],.equal 4 2 7 8⟩
  | 7 => ⟨[.put ⟨9,8,1⟩],.go 9⟩
  | 8 => ⟨[.put ⟨4,8,1⟩],.go 9⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 10) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 10) (m n : Memory) (k : ℕ) := Trace (machine blocks) (At b m) (At c n) k m.heap.keys.card

private theorem seq {b c d : Fin 10} {m n t : Memory} {k j : ℕ} (lo : Run b c m n k) (hi : Run c d n t j)
    (keys : n.heap.keys=m.heap.keys) : Run b d m t (k+j) := by simpa [keys] using lo.then_ hi

private theorem ready {h : Storage} {a : ℕ} (live : a∈h.keys) : ∃ row, h.lookup a=some row :=
  Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))

def leftHeap (h : Storage) (root : ℕ) (left : Option ℕ) (newFirst : Word) := setField h (left.getD root) 1 newFirst
def rightHeap (h : Storage) (root : ℕ) (right : Option ℕ) (newLast : Word) := setField h (right.getD root) 8 newLast

theorem left_link (m : Memory) (root : ℕ) (left : Option ℕ) (newFirst : Word)
    (rootReg : m.regs 9=.ptr root) (leftReg : m.regs 3=ptr left) (null : m.regs 2=.nil) (val : m.regs 7=newFirst)
    (live : left.getD root∈m.heap.keys) :
    Run 3 6 m {m with heap:=leftHeap m.heap root left newFirst} 3 := by
  obtain ⟨row,lk⟩ := ready live
  cases left with
  | none =>
    have a := block blocks (b:=3) (dst:=4) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,leftReg,null,ptr])
    have b := block blocks (b:=4) (dst:=6) (m:=m) (n:={m with heap:=leftHeap m.heap root none newFirst})
      (by simp only [Option.getD_none] at lk; simp [blocks,runOps,Op.apply,change,rootReg,val,leftHeap,setField,lk]) rfl
    simpa [blocks,Op.allocations] using a.then_ b
  | some i =>
    have a := block blocks (b:=3) (dst:=5) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,leftReg,null,ptr])
    have b := block blocks (b:=5) (dst:=6) (m:=m) (n:={m with heap:=leftHeap m.heap root (some i) newFirst})
      (by simp only [Option.getD_some] at lk; simp [blocks,runOps,Op.apply,change,leftReg,val,ptr,leftHeap,setField,lk]) rfl
    simpa [blocks,Op.allocations] using a.then_ b

theorem right_link (m : Memory) (root : ℕ) (right : Option ℕ) (newLast : Word)
    (rootReg : m.regs 9=.ptr root) (rightReg : m.regs 4=ptr right) (null : m.regs 2=.nil) (val : m.regs 1=newLast)
    (live : right.getD root∈m.heap.keys) :
    Run 6 9 m {m with heap:=rightHeap m.heap root right newLast} 3 := by
  obtain ⟨row,lk⟩ := ready live
  cases right with
  | none =>
    have a := block blocks (b:=6) (dst:=7) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,rightReg,null,ptr])
    have b := block blocks (b:=7) (dst:=9) (m:=m) (n:={m with heap:=rightHeap m.heap root none newLast})
      (by simp only [Option.getD_none] at lk; simp [blocks,runOps,Op.apply,change,rootReg,val,rightHeap,setField,lk]) rfl
    simpa [blocks,Op.allocations] using a.then_ b
  | some i =>
    have a := block blocks (b:=6) (dst:=8) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,rightReg,null,ptr])
    have b := block blocks (b:=8) (dst:=9) (m:=m) (n:={m with heap:=rightHeap m.heap root (some i) newLast})
      (by simp only [Option.getD_some] at lk; simp [blocks,runOps,Op.apply,change,rightReg,val,ptr,rightHeap,setField,lk]) rfl
    simpa [blocks,Op.allocations] using a.then_ b

def lastAddr (xs : List Cell) : Option ℕ := xs.getLast?.map Cell.addr

def lastWord (prev : Option ℕ) (xs : List Cell) : Word := ptr ((lastAddr xs).or prev)

def firstWord (xs : List Cell) (after : Option ℕ) : Word := if xs=[] then ptr after else head xs

def tailHeap (h : Storage) (xs : List Cell) (after : Option ℕ) :=
  match lastAddr xs with | none => h | some a => setField h a 1 (ptr after)

def linked (h : Storage) (root : ℕ) (prev after : Option ℕ) (xs : List Cell) :=
  rightHeap (leftHeap (tailHeap h xs after) root prev (firstWord xs after)) root after (lastWord prev xs)

theorem lastFrom_eq (xs : List Cell) (prev : Option ℕ) : SourceRows.lastFrom (ptr prev) xs=lastWord prev xs := by
  induction xs generalizing prev with
  | nil => simp [SourceRows.lastFrom,lastWord,lastAddr,ptr]
  | cons q xs ih =>
    change SourceRows.lastFrom (ptr (some q.addr)) xs=_
    rw [ih]
    cases xs with
    | nil => rfl
    | cons a tail =>
      have ex : ∃ z, (a::tail).getLast?=some z := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by simp))
      obtain ⟨z,h⟩ := ex
      simp [lastWord,lastAddr,List.getLast?_cons_cons,h]

theorem tail_keys (h : Storage) (xs : List Cell) (after : Option ℕ) : (tailHeap h xs after).keys=h.keys := by
  unfold tailHeap; split <;> first | rfl | apply set_keys

theorem linked_keys (h : Storage) (root : ℕ) (prev after : Option ℕ) (xs : List Cell) :
    (linked h root prev after xs).keys=h.keys := by simp [linked,leftHeap,rightHeap,set_keys,tail_keys]

theorem attach_tail (m : Memory) (xs : List Cell) (prev after : Option ℕ)
    (first : m.regs 5=head xs) (last : m.regs 1=lastWord prev xs)
    (next : m.regs 4=ptr after) (null : m.regs 2=.nil) (live : ∀ i∈lastAddr xs, i∈m.heap.keys) :
    Run 0 3 m ⟨Function.update m.regs 7 (firstWord xs after),tailHeap m.heap xs after⟩ 4 := by
  cases xs with
  | nil =>
    have a := block blocks (b:=0) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,first,head,null])
    have b := block blocks (b:=2) (dst:=3) (m:=m) (n:=⟨Function.update m.regs 7 (ptr after),m.heap⟩)
      (by simp [blocks,runOps,Op.apply,next]) rfl
    have run : Run 0 3 m ⟨Function.update m.regs 7 (ptr after),m.heap⟩ 3 := by simpa [blocks,Op.allocations] using a.then_ b
    simpa [firstWord,tailHeap,lastAddr] using run.weaken (show 3≤4 by decide) le_rfl
  | cons q qs =>
    have ex : ∃ z, (q::qs).getLast?=some z := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr (by simp))
    obtain ⟨z,zLast⟩ := ex
    obtain ⟨row,lk⟩ := ready (live z.addr (by simp [lastAddr,zLast]))
    have lreg : m.regs 1=.ptr z.addr := by simpa [lastWord,lastAddr,zLast,ptr] using last
    have a := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,first,head,null])
    have b := block blocks (b:=1) (dst:=3) (m:=m)
      (n:=⟨Function.update m.regs 7 (head (q::qs)),setField m.heap z.addr 1 (ptr after)⟩)
      (by simp [blocks,runOps,Op.apply,change,lreg,lk,next,first,setField]) rfl
    simpa [blocks,Op.allocations,tailHeap,lastAddr,zLast,firstWord] using a.then_ b

/-- The machine handles empty packets and missing left or right guards; with
both guards missing, it sets both fields of the same root record. -/
theorem attach (m : Memory) (root : ℕ) (prev after : Option ℕ) (xs : List Cell)
    (first : m.regs 5=head xs) (last : m.regs 1=lastWord prev xs)
    (left : m.regs 3=ptr prev) (right : m.regs 4=ptr after) (null : m.regs 2=.nil) (hdr : m.regs 9=.ptr root)
    (live : ∀ i∈lastAddr xs, i∈m.heap.keys) (plive : prev.getD root ∈ m.heap.keys) (slive : after.getD root ∈ m.heap.keys) :
    Run 0 9 m ⟨Function.update m.regs 7 (firstWord xs after),linked m.heap root prev after xs⟩ 10 := by
  let k : Memory := ⟨Function.update m.regs 7 (firstWord xs after),tailHeap m.heap xs after⟩
  let j : Memory := {k with heap:=leftHeap k.heap root prev (firstWord xs after)}
  have a := attach_tail m xs prev after first last right null live
  have b := left_link k root prev (firstWord xs after) (by simp [k,Function.update,hdr]) (by simp [k,Function.update,left])
    (by simp [k,Function.update,null]) (by simp [k]) (by simpa [k,tail_keys] using plive)
  have c := right_link j root after (lastWord prev xs) (by simp [j,k,Function.update,hdr]) (by simp [j,k,Function.update,right])
    (by simp [j,k,Function.update,null]) (by simp [j,k,Function.update,last])
    (by simpa [j,k,leftHeap,set_keys,tail_keys] using slive)
  exact seq (seq a b (tail_keys m.heap xs after)) c (by simp [k,leftHeap,set_keys,tail_keys])


end DCH.Merger.Physical.SourceSplice
