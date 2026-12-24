module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginClear
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bands MergerBands.Gaps SymbolicCreate
namespace Origins
variable {B : MergerInit.Retain.Book} {x : Data}

def regs : Fin 16 ↪ Fin R_core := ⟨work,fun _ _ e =>
  Fin.castAdd_injective 16 K (scanMap.injective e)⟩
def same (s t : Bank) := t.heap = s.heap ∧
  ∀ i, (∀ j, work j ≠ i) → t.reg i = s.reg i

variable {s t : Bank} {I : Inputs} {b : Bool} {f : Heap} {gs : List SymGap} {g : SymGap}

theorem same.slot (a : same s t) (i : Port) : Bands.slot t i = Bands.slot s i :=
  a.2 _ fun j => apart i (MergerInit.Machine.low j)

theorem same.size (a : same s t) : t.size = s.size := by rw [Store.size,a.1];rfl

theorem lift {p : TieBookWrapper.Code} {u : Mem} {k : ℕ}
    (go : p.Runs (scratch s) u k s.size) (hp : u.heap = s.heap) :
    ∃ t, (RegisterMap.program p regs).Runs s t k s.size ∧ same s t ∧ scratch t = u := by
  change p.Runs (RegisterMap.gather regs s) _ _ _ at go
  have run := RegisterMap.runs _ regs s.reg go
  rw [RegisterMap.store_gather] at run
  exact ⟨_,run,⟨hp,fun _ => RegisterMap.outside regs _ _⟩,RegisterMap.gather_store ..⟩

def setup : Bands.Code :=
  .seq (pin 8) (rCopy (pin 13) (work 0)) (.seq (pin 8) (rClear (work 8))
    (RegisterMap.program (start.toRoutine 8) regs))

theorem setup_runs (a : Staged x I b f s) :
    ∃ t, setup.Runs s t 12 s.size ∧ same s t ∧ At (book I x b) s.heap (scratch t) (Archive.cells I b) := by
  let u := s.put (work 0) (slot s 13)
  let v := u.put (work 8) .nil
  have ne : work 0 ≠ work 8 := regs.injective.ne (by decide)
  have ptr : (scratch v).reg 0 = slot s 13 := by
    change v.reg (work 0) = _;simp only [v,u,Store.put,Function.update_of_ne ne,Function.update_self]
  have nil : (scratch v).reg 8 = .nil := by
    change v.reg (work 8) = _;simp only [v,Store.put,Function.update_self]
  have h : MergerInit.Retain.Records (book I x b) (scratch v).heap ((scratch v).reg 0) (plan I b) := by rw [ptr];exact a.records
  obtain ⟨x,go,hp,q,_⟩ := start_runs (fun _ _ => id) h nil
  obtain ⟨t,run,save,eq⟩ := lift (s:=v) go hp
  rw [plan_cells] at q
  refine ⟨t,(Routine.seq_runs (pin 8) (rCopy_runs s (pin 13) (work 0))
    (Routine.seq_runs (pin 8) (rClear_runs u (work 8)) run)).mono le_rfl
      (max_le le_rfl (max_le le_rfl le_rfl)),⟨save.1,?_⟩,eq.symm ▸ q⟩
  intro i apart_
  exact (save.2 _ apart_).trans ((Function.update_of_ne (apart_ 8).symm ..).trans
    (Function.update_of_ne (apart_ 0).symm ..))

def nextCell : Bands.Code := RegisterMap.program pop regs

theorem nextCell_runs (inc : HeapSub f s.heap) (a : At B f (scratch s) (gs++[g])) :
    ∃ t, nextCell.Runs s t 13 s.size ∧ same s t ∧ At B f (scratch t) gs ∧
      MergerInit.Retain.Col B t.heap (t.reg (work 4)) g.lo ∧ MergerInit.Retain.Col B t.heap (t.reg (work 5)) g.hi := by
  obtain ⟨x,go,hp,post,lo,hi⟩ := pop_runs inc a
  obtain ⟨t,run,save,eq⟩ := lift (s:=s) go hp
  subst x
  exact ⟨_,run,save,post,by rw [save.1];exact lo.mono inc,by rw [save.1];exact hi.mono inc⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
