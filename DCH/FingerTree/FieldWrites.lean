module

public import DCH.FingerTree.Machine
import Mathlib.Tactic

/-! A well-addressed instruction stream always runs. Each field of the final
heap equals its last write in program order, or its initial value. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code
open PointerMachine

def read (m : Storage) (addr : ℕ) (field : Fin 9) : Option Word := (m.lookup addr).map (· field)

def ready (reg : Registers) (m : Storage) (code : List Put) : Prop :=
  ∀ op ∈ code, ∃ addr, reg op.dest = .ptr addr ∧ (m.lookup addr).isSome

def observed (reg : Registers) (code : List Put) (addr : ℕ) (j : Fin 9) (old : Option Word) : Option Word :=
  code.foldl (fun v op => if reg op.dest = .ptr addr ∧ op.field = j then some (reg op.src) else v) old

theorem one_write (reg : Registers) (m : Storage) (op : Put) (addr : ℕ) (v : Fin 9 → Word)
    (dest : reg op.dest = .ptr addr) (cell : m.lookup addr = some v) :
    ∃ mem, change reg op m = some mem ∧
      (∀ u, (mem.lookup u).isSome = (m.lookup u).isSome) ∧
      ∀ u f, read mem u f = observed reg [op] u f (read m u f) := by
  let new := m.insert addr (Function.update v op.field (reg op.src))
  refine ⟨new,by simp [change,dest,cell,new],?_,?_⟩
  · intro u
    by_cases he : u = addr
    · subst u; simp [new,cell]
    · simp [new,Finmap.lookup_insert_of_ne,he]
  · intro u f
    by_cases he : u = addr
    · subst u
      by_cases hf : f = op.field
      · subst f
        simp [new,read,observed,cell,dest]
      · simp [new,read,observed,cell,dest,Ne.symm hf,Function.update_of_ne hf]
    · simp [new,read,observed,dest,Finmap.lookup_insert_of_ne,he,Ne.symm he]

theorem fields_final (code : List Put) (reg : Registers) (mem : Storage) (ok : ready reg mem code) :
    ∃ done_, changes reg mem code = some done_ ∧
      ∀ u f, read done_ u f = observed reg code u f (read mem u f) := by
  induction code generalizing mem with
  | nil => exact ⟨mem,rfl,fun _ _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨addr,hd,hs⟩ := ok op (by simp)
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨after_,he,hdom,hw⟩ := one_write reg mem op addr v hd hv
    have live : ready reg after_ ops := by
      intro op hop
      obtain ⟨a,ha,hm⟩ := ok op (List.mem_cons_of_mem _ hop)
      exact ⟨a,ha,by rw [hdom]; exact hm⟩
    obtain ⟨done_,hc,final⟩ := ih after_ live
    refine ⟨done_,by simpa [changes,he] using hc,?_⟩
    intro u f
    rw [final,hw]
    rfl

/-- A concrete call to the physical pointer machine with total-correctness
and explicit readback of every final storage field. -/
theorem total_execution (code : List Put) (reg : Registers) (mem : Storage) (ok : ready reg mem code) :
    ∃ done_, ∃ run : (machine code).Call (state code 0 reg mem)
      (state code ⟨code.length,by omega⟩ reg done_), run.time = code.length ∧
      ∀ u f, read done_ u f = observed reg code u f (read mem u f) := by
  obtain ⟨mem',hc,hr⟩ := fields_final code reg mem ok
  obtain ⟨call,ht⟩ := execution code reg mem mem' hc
  exact ⟨mem',call,ht,hr⟩

end DCH.FingerTree.Code
