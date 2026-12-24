module

public import DCH.Merger.Machine.SoloGeometry
public import DCH.Merger.Machine.RetireSource
import Mathlib.Tactic

/-! Recognize the retained-coordinate branch from the public locator
and the actual packet head. Equality of base addresses is insufficient,
as both coordinates can agree with distinct caller allocations. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.RetainedTest
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def blocks (b : Fin 5) : Block (Fin 5) :=
  match b.val with
  | 0 => ⟨[.clear 2],.equal 1 2 3 1⟩
  | 1 => ⟨[.read 0 0 3,.read 1 0 4,.read 3 0 5,.read 4 0 6],.equal 5 6 2 3⟩
  | 2 => ⟨[.read 3 1 5,.read 4 1 6],.equal 5 6 4 3⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 5) (m : Memory) := state blocks (entry blocks b) m
def answer (b : Bool) : Fin 5 := if b then 4 else 3

theorem run (m : Memory) (q : Cell) (xs : List Cell) (old : HasPayload m.heap q)
    (fresh : Chain m.heap 1 xs) (p : m.regs 0=.ptr q.addr) (x : m.regs 1=head xs) :
    ∃ n : Memory, Trace (machine blocks) (At 0 m) (At (answer (decide (xs.head?.map Cell.point=some q.point))) n)
      10 m.heap.keys.card ∧ n.heap=m.heap ∧ ∀ i : Fin 10, (i=0 ∨ i=1 ∨ 7 ≤ i.val) → n.regs i=m.regs i := by
  let z := m.set 2 .nil
  have a (dst : Fin 5) (jump : Jump.target (blocks 0).2 z=some dst) :
      Trace (machine blocks) (At 0 m) (At dst z) 2 m.heap.keys.card := by
    have t := block blocks (b:=0) (dst:=dst) (m:=m) (n:=z) rfl jump
    simpa [blocks,Op.allocations] using t
  cases xs with
  | nil =>
    have t := a 3 (by simp [blocks,Jump.target,z,Memory.set,x,head,Function.update])
    exact ⟨z,t.weaken (by decide) le_rfl,rfl,by intro i h; rcases h with h|h|h <;> simp [z,Memory.set,Function.update,show i≠2 from by omega]⟩
  | cons u us =>
    have b := a 1 (by simp [blocks,Jump.target,z,Memory.set,x,head,Function.update])
    obtain ⟨ro,lo,po⟩ := fetch old.1
    obtain ⟨bo,lb,xo,yo⟩ := old.2
    obtain ⟨rn,ln,pn,_,⟨bn,lbn,xn,yn⟩,_⟩ := fresh
    let s := (((z.set 3 (.ptr q.base)).set 4 (.ptr u.base)).set 5 (.scalar q.point.1)).set 6 (.scalar u.point.1)
    have step1 (dst : Fin 5) (jump : Jump.target (blocks 1).2 s=some dst) :
        Trace (machine blocks) (At 1 z) (At dst s) 5 m.heap.keys.card := by
      have t := block blocks (b:=1) (dst:=dst) (m:=z) (n:=s)
        (by simp [blocks,runOps,Op.apply,z,s,Memory.set,p,x,head,lo,po,ln,pn,lb,lbn,xo,xn,Function.update]) jump
      simpa [blocks,Op.allocations,z,Memory.set] using t
    have keep (i : Fin 10) (h : i=0 ∨ i=1 ∨ 7 ≤ i.val) : s.regs i=m.regs i := by
      have h2 : i≠2 := by omega
      have h3 : i≠3 := by omega
      have h4 : i≠4 := by omega
      have h5 : i≠5 := by omega
      have h6 : i≠6 := by omega
      simp [s,z,Memory.set,Function.update,h2,h3,h4,h5,h6]
    by_cases ex : q.point.1=u.point.1
    · have c := step1 2 (by simp [blocks,Jump.target,s,Memory.set,Function.update,ex])
      let t := (s.set 5 (.scalar q.point.2)).set 6 (.scalar u.point.2)
      have step2 (dst : Fin 5) (jump : Jump.target (blocks 2).2 t=some dst) :
          Trace (machine blocks) (At 2 s) (At dst t) 3 m.heap.keys.card := by
        have next := block blocks (b:=2) (dst:=dst) (m:=s) (n:=t)
          (by simp [blocks,runOps,Op.apply,t,s,z,Memory.set,Function.update,lb,lbn,yo,yn]) jump
        simpa [blocks,Op.allocations,s,z,Memory.set] using next
      have eq : u.point=q.point ↔ q.point.2=u.point.2 := ⟨fun h => (congrArg Prod.snd h).symm,fun h => (Prod.ext ex h).symm⟩
      have e := step2 (answer (decide (u.point=q.point))) (by by_cases ey : q.point.2=u.point.2 <;> simp [blocks,Jump.target,t,Memory.set,Function.update,answer,eq,ey])
      refine ⟨t,by simpa using (b.then_ c).then_ e,rfl,?_⟩
      intro i hi
      simp [t,Memory.set,Function.update,show i≠5 from by omega,show i≠6 from by omega,keep i hi]
    · have e := step1 3 (by simp [blocks,Jump.target,s,Memory.set,Function.update,ex])
      have ne : u.point≠q.point := fun h => ex (congrArg Prod.fst h).symm
      exact ⟨s,by simpa [ne,answer] using (b.then_ e).weaken (show 2+5≤10 by decide) le_rfl,rfl,keep⟩

/-- Under the public replacement contract the code branches on membership
in the entire replacement list, despite reading at most its first shell. -/
theorem correct {I : Inputs} {d : Bool} {q : Cell} {xs : List Cell} {m : Memory}
    (legal : I.Legal) (edit : LegalReplace I d q.point (xs.map Cell.point)) (old : HasPayload m.heap q)
    (fresh : Chain m.heap 1 xs) (p : m.regs 0=.ptr q.addr) (x : m.regs 1=head xs) :
    ∃ n : Memory, Trace (machine blocks) (At 0 m) (At (answer (decide (q.point∈xs.map Cell.point))) n)
      10 m.heap.keys.card ∧ n.heap=m.heap ∧ ∀ i : Fin 10, (i=0 ∨ i=1 ∨ 7 ≤ i.val) → n.regs i=m.regs i := by
  have same : xs.head?.map Cell.point=some q.point ↔ q.point∈xs.map Cell.point := by
    cases xs with
    | nil => simp
    | cons a rest =>
      simp only [List.head?_cons,Option.map_some,Option.some.injEq,List.map_cons]
      exact ⟨fun e => e ▸ List.mem_cons_self,fun h => (List.cons.inj (Solo.retain_one legal edit h)).1⟩
  simpa only [same] using run m q xs old fresh p x

end DCH.Merger.Physical.RetainedTest
