module

public import DCH.Merger.Machine.SoloReplace
public import DCH.Merger.Machine.SoloCreate
import Mathlib.Tactic

/-! A single pointer program with public create and replace entries for
the closed class having an empty input side. A null persistent-header
register identifies initial creation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SoloMachine
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open SoloReplace (count)

def gate (b : Fin 3) : Block (Fin 3) :=
  if b=0 then ⟨[.clear 2],.equal 9 2 1 2⟩ else ⟨[],.stop⟩

abbrev body := Branch.eitherCode SoloCreate.text_ SoloReplace.text_
abbrev createAt := Link.left (count SoloReplace.text_) SoloCreate.start
abbrev modifyAt := Link.right (count SoloCreate.text_) SoloReplace.start
def next (i : Label gate) := if i=entry gate 1 then createAt else modifyAt
abbrev text_ := Branch.switchCode (instruction gate) body next
abbrev start := Link.left (count body) (entry gate 0)
abbrev program := standard text_ start
abbrev createPos (i : Fin (count SoloCreate.text_)) := Link.right (Fintype.card (Pos gate)) (Link.left (count SoloReplace.text_) i)
abbrev modifyPos (i : Fin (count SoloReplace.text_)) := Link.right (Fintype.card (Pos gate)) (Link.right (count SoloCreate.text_) i)

theorem create_code (i) : text_ (createPos i)=Link.rename createPos (SoloCreate.text_ i) := by
  rw [text_,createPos,Branch.switch_right,body,Branch.either_left,SoloReplace.rename_comp]; rfl

theorem modify_code (i) : text_ (modifyPos i)=Link.rename modifyPos (SoloReplace.text_ i) := by
  rw [text_,modifyPos,Branch.switch_right,body,Branch.either_right,SoloReplace.rename_comp]; rfl

theorem distinct : entry gate 2 ≠ entry gate 1 := by
  intro eq
  exact (by decide : (2 : Fin 3)≠1) (congrArg Sigma.fst ((Fintype.equivFin (Pos gate)).injective eq))

theorem enter (m : Memory) : let b : Fin 3 := if m.regs 9=.nil then 1 else 2
    Trace (withCode text_) ⟨start,m.regs,m.heap⟩
      ⟨Link.right _ (next (entry gate b)),(m.set 2 .nil).regs,m.heap⟩ 3 m.heap.keys.card := by
  dsimp only
  let n := m.set 2 .nil
  have t := block gate (b:=0) (dst:=if m.regs 9=.nil then 1 else 2) (m:=m) (n:=n) rfl
    (by simp [gate,Jump.target,n,Memory.set,Function.update])
  have stop : instruction gate (entry gate (if m.regs 9=.nil then 1 else 2))=.halt := by
    split <;> apply halt gate (m:=n) <;> rfl
  simpa [gate,Op.allocations,Link.liftState,Flow.state,n,Memory.set] using Branch.head body next t stop

set_option maxHeartbeats 3000000 in
theorem create_run (m : Memory) (xs : List Cell) (source : Chain m.heap 1 xs) (blank : m.regs 9=.nil)
    (input : (if m.regs 0=.nil then m.regs 1 else m.regs 0)=head xs) :
    ∃ (r : CallResult program.machine.State) (root : ℕ), program.evaluates ⟨start,m.regs,m.heap⟩ r ∧
      r.output=xs.map Cell.addr ∧ Thread r.state.heap root xs ∧ r.state.reg 9=.ptr root ∧
      r.time≤14*xs.length+26 ∧ r.peak≤m.heap.keys.card+1+xs.length ∧ r.state.heap.keys.card=m.heap.keys.card+1 := by
  let n := m.set 2 .nil
  have e : Trace program.machine ⟨start,m.regs,m.heap⟩
      (Link.liftState (a:=SoloCreate.text_) text_ createPos ⟨SoloCreate.start,n.regs,n.heap⟩) 3 m.heap.keys.card := by
    simpa only [blank,ite_true,next,n,Link.liftState,Memory.set,createPos,createAt] using enter m
  obtain ⟨v,root,ev,ids,thread,reg,tm,pk,sz⟩ := SoloCreate.run n xs source (by simpa [n,Memory.set,Function.update] using input)
  obtain ⟨r,call,ro,rr,rh,rt,rp⟩ := Branch.continueCall (ca:=SoloCreate.start) (la:=SoloCreate.start) (ra:=SoloCreate.start)
    (cb:=start) (lb:=start) (rb:=start) createPos create_code e ev
  exact ⟨r,root,call,ro.trans ids,rh ▸ thread,rr ▸ reg,by omega,by change v.peak≤m.heap.keys.card+1+xs.length at pk; omega,rh ▸ sz⟩

set_option maxHeartbeats 3000000 in
theorem replace_run (I : Inputs) (d : Bool) (legal : I.Legal) (m : Memory) (root : ℕ) (pre post xs : List Cell) (q : Cell)
    (edit : LegalReplace I d q.point (xs.map Cell.point)) (values : I.side d=(pre++q::post).map Cell.point)
    (src : Thread m.heap root (pre++q::post)) (fresh : Chain m.heap 1 xs)
    (apart : (xs.map Cell.addr).Disjoint (root::(pre++q::post).map Cell.addr))
    (p : m.regs 0=.ptr q.addr) (a : m.regs 1=head xs) (h : m.regs 9=.ptr root) :
    ∃ r : CallResult program.machine.State, program.evaluates ⟨start,m.regs,m.heap⟩ r ∧
      r.output=(SoloReplace.report q xs).map Cell.addr ∧ Thread r.state.heap root (pre++SoloReplace.install q xs++post) ∧
      r.state.reg 9=.ptr root ∧ r.time≤14*xs.length+44 ∧ r.peak≤m.heap.keys.card+xs.length ∧
      r.state.heap.keys.card+SoloReplace.released q xs=m.heap.keys.card := by
  let n := m.set 2 .nil
  have e : Trace program.machine ⟨start,m.regs,m.heap⟩
      (Link.liftState (a:=SoloReplace.text_) text_ modifyPos ⟨SoloReplace.start,n.regs,n.heap⟩) 3 m.heap.keys.card := by
    simpa [h,next,distinct,n,Link.liftState,Memory.set,modifyPos,modifyAt] using enter m
  obtain ⟨v,out⟩ := SoloReplace.run I d legal n root pre post xs q edit values src fresh apart
    (by simp [n,Memory.set,Function.update,p]) (by simp [n,Memory.set,Function.update,a]) (by simp [n,Memory.set,Function.update,h])
  obtain ⟨r,call,ro,rr,rh,rt,rp⟩ := Branch.continueCall (ca:=SoloReplace.start) (la:=SoloReplace.start) (ra:=SoloReplace.start)
    (cb:=start) (lb:=start) (rb:=start) modifyPos modify_code e out.call
  have tm := out.time
  have pk : v.peak≤m.heap.keys.card+xs.length := out.peak
  exact ⟨r,call,ro.trans out.result,rh ▸ out.source,rr ▸ out.header,by omega,by omega,rh ▸ out.footprint⟩

end DCH.Merger.Physical.SoloMachine
