module
public import DCH.Unified.Merger.DisjointCoreCreate.Cursor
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

namespace Bands
abbrev Port := Fin 19
abbrev Code := Routine R_core 10
def pin (i : Port) := Fin.castAdd spare (Fin.castAdd 16 i)
def work (i : Fin 16) := scanMap (MergerInit.Machine.low i)
def slot (s : Bank) (i : Port) := s.reg (pin i)
def scratch (s : Bank) : Mem := (RegisterMap.gather scanMap s).base

def call (p : MergerInit.Machine.Code) (i j : Port) : Code :=
  .seq (pin 8) (rCopy (pin i) (work 0))
    (.seq (pin 8) (rCopy (pin j) (work 1)) (RegisterMap.program p scanMap))

variable {s : Bank} {i j : Port}

theorem apart (i : Port) (j : Fin (16+K)) : scanMap j ≠ pin i := by
  intro e
  have v := congrArg Fin.val e
  change 19+j.val = i.val at v
  omega

theorem call_runs {p : MergerInit.Machine.Code} {k n : ℕ} (room : s.size ≤ n)
    {Post : Mem → Prop}
    (run : ∀ a : Mem, a.heap = s.heap → a.reg 0 = slot s i → a.reg 1 = slot s j →
      ∃ b, Run p a b k n ∧ Post b) :
    ∃ t, (call p i j).Runs s t (k+4) n ∧ Post (scratch t) ∧ ∀ a, slot t a = slot s a := by
  let u := s.put (work 0) (slot s i)
  let v := u.put (work 1) (slot s j)
  have save (l : Fin 16) (r : Port) : pin r ≠ work l := (apart r _).symm
  have z : work 0 ≠ work 1 := fun h => (by decide : (0 : Fin 16) ≠ 1)
    (Fin.castAdd_injective 16 K (scanMap.injective h))
  have eq : u.reg (pin j) = slot s j := Function.update_of_ne (save 0 j) ..
  have a : (rCopy (F:=10) (pin i) (work 0)).Runs s u 1 s.size := rCopy_runs ..
  have b : (rCopy (F:=10) (pin j) (work 1)).Runs u v 1 s.size := by
    have go := rCopy_runs u (pin j) (work 1)
    rw [eq] at go;exact go
  have x : (scratch v).reg 0 = slot s i := by
    change v.reg (work 0) = _;simp [v,u,Store.put,z]
  have y : (scratch v).reg 1 = slot s j := by
    change v.reg (work 1) = _;simp [v,Store.put]
  obtain ⟨m,go,post⟩ := run _ rfl x y
  obtain ⟨e,act⟩ := go ((RegisterMap.gather scanMap v).extra (R:=16) (K:=K))
  rw [scratch,Store.extend_base] at act
  have main := RegisterMap.runs _ scanMap v.reg act
  rw [RegisterMap.store_gather] at main
  let t := RegisterMap.store scanMap v.reg (m.extend e)
  have got : scratch t = m := by
    refine (Store.mk.injEq ..).mpr ⟨?_,rfl⟩
    funext l
    exact (RegisterMap.inside scanMap v.reg (m.extend e).reg (MergerInit.Machine.low l)).trans
      (read_low ..)
  refine ⟨t,(Routine.seq_runs _ a (Routine.seq_runs _ b main)).mono (by omega)
    (max_le room (max_le room le_rfl)),got.symm ▸ post,?_⟩
  intro r
  exact (RegisterMap.outside scanMap v.reg _ (apart r)).trans
    ((Function.update_of_ne (save 1 r) ..).trans (Function.update_of_ne (save 0 r) ..))

def storePair (a b : Fin 16) (c d : Port) : Code :=
  .seq (pin 8) (rCopy (work a) (pin c)) (rCopy (work b) (pin d))

theorem storePair_runs (s : Bank) (a b : Fin 16) (c d : Port) (ne : c ≠ d) :
    ∃ t, (storePair a b c d).Runs s t 3 s.size ∧ t.heap = s.heap ∧
      slot t c = (scratch s).reg a ∧ slot t d = (scratch s).reg b ∧
      ∀ r, r ≠ c → r ≠ d → slot t r = slot s r := by
  have inj : Function.Injective pin := fun _ _ e => Fin.ext (congrArg (@Fin.val R_core) e)
  let u := s.put (pin c) (s.reg (work a))
  have eq : u.reg (work b) = s.reg (work b) :=
    Function.update_of_ne (apart c (MergerInit.Machine.low b)) ..
  refine ⟨_,(Routine.seq_runs (pin 8) (rCopy_runs s (work a) (pin c))
    (rCopy_runs u (work b) (pin d))).mono le_rfl (max_le le_rfl le_rfl),rfl,?_,?_,?_⟩
  · exact (Function.update_of_ne (inj.ne ne) ..).trans (Function.update_self ..)
  · exact (Function.update_self ..).trans eq
  intro r h k
  exact (Function.update_of_ne (inj.ne k) ..).trans (Function.update_of_ne (inj.ne h) ..)

end Bands

end DCH.Unified.Merger.DisjointCoreCreate
