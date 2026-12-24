module

public import DCH.Merger.Program
import Mathlib.Tactic

/-! # Traversal of a list of output locators

This pointer-machine loop follows list cells and dereferences each locator.
Projection of the register trace at label 4 gives the base addresses in their
published order. The execution reads the heap and allocates no scratch cells.
-/

@[expose] public section

namespace DCH.Merger
open PointerMachine

/-- Register zero is the cursor, register one is null, and registers two and
three receive the current locator and base address. -/
abbrev listMachine : PointerMachine where
  registers := 4
  labels := 6
  fields := 2
  code := fun i => match i.val with
    | 0 => .clear 1 1
    | 1 => .equal 0 1 5 2
    | 2 => .read 0 0 2 3
    | 3 => .read 2 0 3 4
    | 4 => .read 0 1 0 1
    | _ => .halt

abbrev traversalProgram : Program where
  machine := listMachine
  createLabel := 0
  replaceLeft := 0
  replaceRight := 0
  port := ⟨fun i => (⟨i, by omega⟩ : Fin 4),fun _ _ h => Fin.ext (congrArg (Fin.val (n := 4)) h)⟩
  field := Function.Embedding.refl _

/-- Projection of the observations at the end of a successful dereference. -/
def readouts (states : List listMachine.State) : List (Word × Word) :=
  (states.filter (fun s => decide (s.pc = 4))).map (fun s => (s.reg 2,s.reg 3))

private def lwrite (s : listMachine.State) (i : Fin 4) (w : Word) (next : Fin 6) :
    listMachine.State := {s with pc := next, reg := Function.update s.reg i w}

private theorem walk_output {s : listMachine.State} {cells locs bases : List ℕ} (pc : s.pc = 1)
    (null : s.reg 1 = .nil) (nodes : Nodes traversalProgram s.heap (s.reg 0) cells locs)
    (hbase : List.Forall₂ (fun a b => traversalProgram.baseOf s a = some b) locs bases) :
    ∃ last, ∃ run : listMachine.Call s last, run.time = 4*cells.length+1 ∧
      (∀ u ∈ run.states, u.heap = s.heap) ∧
      readouts run.states = List.zipWith (fun a b => (Word.ptr a,Word.ptr b)) locs bases := by
  induction cells generalizing s locs bases with
  | nil =>
    generalize hc : s.reg 0 = cursor at nodes
    cases nodes
    cases hbase
    let z : listMachine.State := {s with pc := 5}
    have hz : listMachine.step s = some z := by simp [step,listMachine,pc,null,hc,z]
    let run : listMachine.Call s z := ⟨[1],[s,z],.stepL ⟨pc.symm,hz⟩ (.refl z),rfl⟩
    refine ⟨z,run,rfl,?_,?_⟩
    · intro u hu; simp only [run,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl <;> rfl
    · simp [run,readouts,pc,z]
  | cons i cells ih =>
    generalize hc : s.reg 0 = cursor at nodes
    cases nodes with
    | @cons _ loc rec _ locs hrec hdata tail =>
      cases hbase with
      | @cons _ b _ bases hb hrest =>
        obtain ⟨lrec,hlrec,haddr⟩ :
            ∃ lrec, s.heap.lookup loc = some lrec ∧ lrec (traversalProgram.field 0) = .ptr b := by
          unfold Program.baseOf at hb
          cases hlookup : s.heap.lookup loc with
          | none => simp [hlookup] at hb
          | some lr =>
            cases hf : lr 0 <;> simp [hlookup,hf] at hb
            exact ⟨lr,rfl,by simpa [hf] using hb⟩
        let s₂ : listMachine.State := {s with pc := 2}
        let s₃ := lwrite s₂ 2 (.ptr loc) 3
        let s₄ := lwrite s₃ 3 (.ptr b) 4
        let s₁ := lwrite s₄ 0 (rec (traversalProgram.field 1)) 1
        have e₁ : listMachine.step s = some s₂ := by simp [step,listMachine,pc,hc,null,s₂]
        have e₂ : listMachine.step s₂ = some s₃ := by
          change rec 0 = .ptr loc at hdata
          simp [step,s₂,s₃,listMachine,lwrite,hc,hrec,hdata]
        have e₃ : listMachine.step s₃ = some s₄ := by
          change lrec 0 = .ptr b at haddr
          simp [step,s₂,s₃,s₄,listMachine,lwrite,hlrec,haddr]
        have e₄ : listMachine.step s₄ = some s₁ := by
          simp [step,s₂,s₃,s₄,s₁,listMachine,lwrite,Function.update,hc,hrec,traversalProgram]
        have cur : s₁.reg 0 = rec (traversalProgram.field 1) := by simp [s₁,lwrite]
        obtain ⟨last,sub,ht,hs,hout⟩ := ih (s := s₁) rfl (by simp [s₁,s₄,s₃,s₂,lwrite,Function.update,null])
          (cur ▸ tail) hrest
        let run : listMachine.Call s last :=
          ⟨1::2::3::4::sub.instructions,s::s₂::s₃::s₄::sub.states,
           .stepL ⟨pc.symm,e₁⟩ (.stepL ⟨rfl,e₂⟩ (.stepL ⟨rfl,e₃⟩ (.stepL ⟨rfl,e₄⟩ sub.exec))),
           sub.halted⟩
        refine ⟨last,run,?_,?_,?_⟩
        · change sub.instructions.length+1+1+1+1 = 4*(cells.length+1)+1
          change sub.instructions.length = _ at ht
          omega
        · intro u hu
          simp only [run,List.mem_cons] at hu
          rcases hu with rfl|rfl|rfl|rfl|hu <;> first | rfl | exact hs _ hu
        · simp [run,readouts,pc,s₂,s₃,s₄,lwrite,Function.update] at hout ⊢
          exact hout

/-- Starting at the entry label, a concrete program reads every locator and
observes its original base address in order. Includes the terminal null check.
It takes precisely four instructions per record plus two setup/terminal steps. -/
theorem traverse_locators {s : listMachine.State} {cells locs bases : List ℕ} (pc : s.pc = 0)
    (nodes : Nodes traversalProgram s.heap (s.reg 0) cells locs)
    (hbase : List.Forall₂ (fun a b => traversalProgram.baseOf s a = some b) locs bases) :
    ∃ last, ∃ run : listMachine.Call s last, run.time = 4*cells.length+2 ∧
      (∀ u ∈ run.states, u.heap = s.heap) ∧
      readouts run.states = List.zipWith (fun a b => (Word.ptr a,Word.ptr b)) locs bases := by
  let t := lwrite s 1 .nil 1
  have hstep : listMachine.step s = some t := by simp [step,listMachine,pc,lwrite,t]
  have ht : t.reg 0 = s.reg 0 := by simp [t,lwrite,Function.update]
  obtain ⟨last,r,hlen,hheap,hread⟩ := walk_output (s := t) rfl (by simp [t,lwrite]) (ht ▸ nodes) hbase
  let run : listMachine.Call s last := ⟨0::r.instructions,s::r.states,.stepL ⟨pc.symm,hstep⟩ r.exec,r.halted⟩
  refine ⟨last,run,?_,?_,?_⟩
  · change r.instructions.length+1 = _
    change r.instructions.length = _ at hlen
    omega
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · exact hheap u hu
  · simp [run,readouts,pc] at hread ⊢
    exact hread

end DCH.Merger
