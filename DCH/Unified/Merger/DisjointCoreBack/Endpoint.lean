module
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

/-- A write to a nullable address. A nil register suppresses the write. -/
def poke (src : Fin 16) (field : Fin 10) (dst : Fin 16) : TieBookWrapper.Code :=
  ifEq src 8 (.skip _ _) (rWrite src field dst)

def Live (h : Heap) (o : Option ℕ) := ∀ i, o = some i → i ∈ h.keys

theorem poke_runs {s : Mem} {o : Option ℕ} {src dst : Fin 16} {w : Word} (j : Fin 10)
    (cur : s.reg src = optPtr o) (nil : s.reg 8 = .nil) (val : s.reg dst = w) (live : Live s.heap o) :
    (poke src j dst).Runs s ⟨s.reg,updField s.heap o j w⟩ 2 s.size := by
  cases o with
  | none =>
    exact (ifEq_true (cur.trans nil.symm) (Routine.skip_runs s)).mono (by decide)
      (max_le le_rfl le_rfl)
  | some k =>
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (live _ rfl))
    have ne : s.reg src ≠ s.reg 8 := by simp [cur,nil,optPtr]
    have go := rWrite_runs s src j dst (show s.reg src = .ptr k from cur) rd
    rw [val] at go
    rw [updField,rd]
    exact (ifEq_false ne go).mono le_rfl (max_le le_rfl le_rfl)

structure Ends where
  root : ℕ
  pre : Option ℕ
  post : Option ℕ
  first : Option ℕ
  last : Option ℕ

namespace Ends
variable {s : Mem} {a : Ends} {h : Heap}

def left (a : Ends) := if a.first.isSome then a.first else a.post
def right (a : Ends) := if a.first.isSome then a.last else a.pre
def top (a : Ends) := if a.pre.isSome then none else some a.root

def patch (a : Ends) (field : Fin 10) (h : Heap) :=
  let g := updField h a.pre 1 (optPtr a.left)
  let f := updField g a.post 0 (optPtr a.right)
  let k := updField f a.first 0 (optPtr a.pre)
  let l := updField k a.last 1 (optPtr a.post)
  updField l a.top field (optPtr a.left)

theorem keys (a : Ends) (field : Fin 10) (h : Heap) : (a.patch field h).keys = h.keys := by
  simp [patch]

def regs (a : Ends) : Fin 16 → Word :=
  ![optPtr a.pre,optPtr a.post,optPtr a.first,optPtr a.last,optPtr a.left,optPtr a.right,
    optPtr a.top,.nil,.nil,.ptr a.root,.nil,.nil,.nil,.nil,.nil,.nil]

structure Ready (a : Ends) (h : Heap) : Prop where
  pre : Live h a.pre
  post : Live h a.post
  first : Live h a.first
  last : Live h a.last
  root : a.root ∈ h.keys

def routine (field : Fin 10) : TieBookWrapper.Code :=
  .seq 8 (poke 0 1 4) (.seq 8 (poke 1 0 5) (.seq 8 (poke 2 0 0)
    (.seq 8 (poke 3 1 1) (poke 6 field 4))))

theorem runs (field : Fin 10) (p : a.Ready h) :
    (routine field).Runs ⟨a.regs,h⟩ ⟨a.regs,a.patch field h⟩ 14 h.keys.card := by
  let g := updField h a.pre 1 (optPtr a.left)
  let f := updField g a.post 0 (optPtr a.right)
  let k := updField f a.first 0 (optPtr a.pre)
  let l := updField k a.last 1 (optPtr a.post)
  have root : Live h a.top := by
    intro i e
    unfold top at e
    split at e
    · contradiction
    cases e;exact p.root
  have one := poke_runs (s:=⟨a.regs,h⟩) (src:=0) (dst:=4) (w:=optPtr a.left) 1 rfl rfl rfl p.pre
  have two := poke_runs (s:=⟨a.regs,g⟩) (src:=1) (dst:=5) (o:=a.post) (w:=optPtr a.right)
    0 rfl rfl rfl (by simpa only [Live,g,updField_keys] using p.post)
  have three := poke_runs (s:=⟨a.regs,f⟩) (src:=2) (dst:=0) (o:=a.first) (w:=optPtr a.pre)
    0 rfl rfl rfl (by simpa only [Live,f,g,updField_keys] using p.first)
  have four := poke_runs (s:=⟨a.regs,k⟩) (src:=3) (dst:=1) (o:=a.last) (w:=optPtr a.post)
    1 rfl rfl rfl (by simpa only [Live,k,f,g,updField_keys] using p.last)
  have five := poke_runs (s:=⟨a.regs,l⟩) (src:=6) (dst:=4) (o:=a.top) (w:=optPtr a.left)
    field rfl rfl rfl (by simpa only [Live,l,k,f,g,updField_keys] using root)
  exact (Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three
    (Routine.seq_runs 8 four five)))).mono le_rfl (by simp [Store.size,l,k,f,g])

end Ends

end DCH.Unified.Merger.DisjointCoreBack
