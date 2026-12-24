module

public import DCH.Machine.ArenaLinks
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Reading and writing ownership links in the two fields appended to
each physical record, while preserving the ordinary data fields. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open RecordFields HeapFrame Merger.Physical.BridgeCode
open scoped Classical

theorem extendedWrite (v : Fin F→Word) (e : Fin 2→Word) (f : Fin 2) (w : Word) :
    Function.update (extend v e) (Fin.natAdd F f) w=extend v (Function.update e f w) := by
  funext j
  apply Fin.addCases (motive:=fun j => Function.update (extend v e) (Fin.natAdd F f) w j=extend v (Function.update e f w) j) _ _ j
  · intro k
    have ne : Fin.castAdd 2 k≠Fin.natAdd F f := fun eq => by have := congrArg Fin.val eq;simp at this;omega
    simp [Function.update_of_ne ne]
  · intro k
    by_cases eq : k=f
    · subst k;simp
    · simp [Function.update_of_ne eq,Function.update_of_ne (Fin.natAdd_inj F |>.not.mpr eq)]

theorem setLink_heap (e : Extra 2) {h : Rows F} {a v} (rd : h.lookup a=some v) (f : Fin 2) (w : Word) :
    (heap e h).insert a (Function.update (extend v (e a)) (Fin.natAdd F f) w)=heap (setLink e (.ptr a) f w) h := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j=a
  · subst j;simp [rd,setLink,extendedWrite]
  · simp [Finmap.lookup_insert_of_ne _ eq,setLink,Function.update_of_ne eq]

abbrev Mem (R F : ℕ) := Store (R+4) (F+2)
abbrev Code (R F : ℕ) := Script (R+4) (F+2)

def head (R : ℕ) := Fin.natAdd R (0 : Fin 4)
def prev (R : ℕ) := Fin.natAdd R (1 : Fin 4)
def next (R : ℕ) := Fin.natAdd R (2 : Fin 4)
def null (R : ℕ) := Fin.natAdd R (3 : Fin 4)
def before (F : ℕ) := Fin.natAdd F (0 : Fin 2)
def after (F : ℕ) := Fin.natAdd F (1 : Fin 2)
def port (r : Fin R) := Fin.castAdd 4 r

def wrap (regs : Fin (R+4) → Word) (e : Extra 2) (h : Rows F) : Mem R F := ⟨regs,heap e h⟩

def blankPtr (d : Fin (R+4)) : Routine (R+4) (F+2) :=
  ⟨2,0,fun i => if i=0 then .alloc d 1 else .halt⟩

theorem blankPtr_runs (s : Mem R F) (d : Fin (R+4)) :
    let a := s.heap.keys.sup Nat.succ
    let t : Mem R F := ⟨Function.update s.reg d (.ptr a),s.heap.insert a (fun _ => .nil)⟩
    (blankPtr d).Runs s t 1 (s.size+1) := by
  dsimp only
  let a := s.heap.keys.sup Nat.succ
  have free : a∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have one : (s.heap.insert a (fun _ => Word.nil)).keys=insert a s.heap.keys := by ext;simp [Finmap.mem_keys]
  exact ⟨(1 : Fin 2),rfl,(FingerTree.Code.Flow.Trace.step (show (blankPtr d).machine.step ((blankPtr d).state (blankPtr d).first s)=
    some ((blankPtr d).state (1 : Fin 2) ⟨_,_⟩) from rfl) (.refl _)).weaken le_rfl
    (by change max s.heap.keys.card (s.heap.insert a _).keys.card≤s.heap.keys.card+1;rw [one,Finset.card_insert_of_notMem free];omega)⟩

def freePtr (d : Fin (R+4)) : Routine (R+4) (F+2) :=
  ⟨2,0,fun i => if i=0 then .release d 1 else .halt⟩

theorem freePtr_runs (s : Mem R F) (d : Fin (R+4)) {a : ℕ} (ptr : s.reg d=.ptr a) (live : a∈s.heap) :
    (freePtr d).Runs s ⟨s.reg,s.heap.erase a⟩ 1 s.size := by
  have ev : (freePtr d).machine.step ((freePtr d).state (freePtr d).first s)=
      some ((freePtr d).state (1 : Fin 2) ⟨s.reg,s.heap.erase a⟩) := by
    simp [freePtr,Routine.machine,Routine.state,PointerMachine.step,ptr,live]
  have cap : (s.heap.erase a).keys.card≤s.size := by rw [Finmap.keys_erase];exact Finset.card_erase_le
  exact ⟨(1 : Fin 2),rfl,(FingerTree.Code.Flow.Trace.step ev (.refl _)).weaken le_rfl (max_le le_rfl cap)⟩

def Owned (h : Rows F) (e : Extra 2) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ xs.toFinset=h.keys ∧ Thread e .nil xs .nil

theorem Owned.live {h : Rows F} {e xs} (owned : Owned h e xs) {a : ℕ} (inside : a∈xs) : a∈h :=
  Finmap.mem_keys.mp (owned.2.1 ▸ List.mem_toFinset.mpr inside)

/-- The arena can occupy a subset of a larger caller heap. -/
structure Resident (h : Rows F) (e : Extra 2) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  live : ∀ {a},a∈xs → a∈h
  thread : Thread e .nil xs .nil

theorem Owned.resident {h : Rows F} {e xs} (ok : Owned h e xs) : Resident h e xs :=
  ⟨ok.1,ok.live,ok.2.2⟩

theorem Owned.insert {h : Rows F} {e xs a} (owned : Owned h e xs) (free : a∉h.keys) (v : Fin F→Word) :
    Owned (h.insert a v) (inserted e xs a) (a::xs) := by
  have miss : a∉xs := fun hi => free (owned.2.1 ▸ List.mem_toFinset.mpr hi)
  exact ⟨List.nodup_cons.mpr ⟨miss,owned.1⟩,by ext i;simp [owned.2.1,Finmap.mem_keys],insert_thread owned.2.2 owned.1 miss⟩

theorem Owned.erase {h : Rows F} {e pre a post} (owned : Owned h e (pre++a::post)) :
    Owned (h.erase a) (unlinked e pre post) (pre++post) := by
  have nd := List.nodup_append.mp owned.1
  have nl : a∉pre := fun hi => nd.2.2 a hi a (.head _) rfl
  have nr := (List.nodup_cons.mp nd.2.1).1
  have subset : List.Sublist (pre++post) (pre++a::post) := (List.Sublist.cons a (List.Sublist.refl post)).append_left pre
  refine ⟨owned.1.sublist subset,?_,unlink_thread owned.2.2 owned.1⟩
  rw [Finmap.keys_erase,←owned.2.1];ext i
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,Finset.mem_erase]
  grind

end DCH.PointerMachine.Arena
