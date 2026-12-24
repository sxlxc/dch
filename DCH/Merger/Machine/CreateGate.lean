module

public import DCH.Merger.Machine.CreateHandles
public import DCH.Merger.Machine.HullRefreshRun
public import DCH.Merger.Machine.BranchCode
import Mathlib.Tactic

/-! Complete creation includes empty input streams. The gate reads
both stored source heads and dispatches to an empty return or to the
ordinary published-hull scan. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

def gate (b : Fin 4) : Block (Fin 4) := match b.val with
  | 0 => ⟨[.read 9 3 4,.read 4 1 4],.equal 4 2 1 3⟩
  | 1 => ⟨[.read 9 4 4,.read 4 1 4],.equal 4 2 2 3⟩
  | _ => ⟨[],.stop⟩

def destination (A B : List Cell) : Fin 4 := if A=[] ∧ B=[] then 2 else 3

theorem gate_roots (m : Memory) {dir l r A B} (prior : HullRefresh.Roots m dir l r A B) (zero : m.regs 2=.nil) :
    ∃ n, Trace (machine gate) (state gate (entry gate 0) m) (state gate (entry gate (destination A B)) n)
      6 m.heap.keys.card ∧ n.heap=m.heap ∧ n.regs 2=.nil ∧ n.regs 9=.ptr dir := by
  let z := (m.set 4 (.ptr l)).set 4 (head A)
  have head_ (xs : List Cell) (root : ℕ) (s : Thread m.heap root xs) : FingerTree.Code.read m.heap root 1=some (head xs) := by
    have v := s.forward.1
    cases xs <;> simpa [nextAt,head] using v
  have lo := doRead (dst:=4) m prior.current prior.leftHeader
  have getL := doRead (dst:=4) (m.set 4 (.ptr l)) (show (m.set 4 (.ptr l)).regs 4=.ptr l by simp [Memory.set]) (head_ A l prior.leftSource)
  have first (b : Fin 4) (jump_ : (gate 0).jump.target z=some b) := block gate (b:=0) (dst:=b) (m:=m) (n:=z)
    (by simp [gate,runOps,lo,getL,z]) jump_
  by_cases a : A=[]
  · have go := first 1 (by simp [gate,Jump.target,z,Memory.set,Function.update,a,head,zero])
    let n := (z.set 4 (.ptr r)).set 4 (head B)
    have root : z.regs 9=.ptr dir := by simpa [z,Memory.set,Function.update] using prior.current
    have hi := doRead (dst:=4) z root prior.rightHeader
    have getR := doRead (dst:=4) (z.set 4 (.ptr r)) (show (z.set 4 (.ptr r)).regs 4=.ptr r by simp [Memory.set]) (head_ B r prior.rightSource)
    have clear : n.regs 2=.nil := by simpa [n,z,Memory.set,Function.update] using zero
    have last := block gate (b:=1) (dst:=destination A B) (m:=z) (n:=n)
      (by simp [gate,runOps,hi,getR,n]) (by cases B <;> simp [gate,Jump.target,n,destination,a,head,Memory.set,Function.update,zero,z])
    exact ⟨n,by simpa [gate,Op.allocations,z,Memory.set] using go.then_ last,rfl,clear,by simpa [n,Memory.set,Function.update] using root⟩
  · have go := first (destination A B) (by cases A <;> simp_all [gate,Jump.target,z,Memory.set,Function.update,destination,head])
    exact ⟨z,go.weaken (by simp [gate]) (by simp [gate,Op.allocations]),rfl,
      by simpa [z,Memory.set,Function.update] using zero,by simpa [z,Memory.set,Function.update] using prior.current⟩

theorem gate_run (m : Memory) {dir l r A B es} (initial : Prepared m dir l r A B es) :
    ∃ n, Trace (machine gate) (state gate (entry gate 0) m) (state gate (entry gate (destination A B)) n)
      6 m.heap.keys.card ∧ n.heap=m.heap ∧ n.regs 2=.nil ∧ n.regs 9=.ptr dir := gate_roots m initial.roots initial.cursor.zero

theorem visible_nonempty (I : Inputs) (nonempty : I.points.Nonempty) : I.visible≠[] := by
  intro empty
  have ev : upperVertices (I.points : Set Point)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have inside : p∈I.visible := mem_upperChain.mpr hp
    simp [empty] at inside
  obtain ⟨p,hp⟩ := nonempty
  have inside := subset_upperClosure (I.points : Set Point) hp
  rw [←upperClosure_upperVertices,ev,upperClosure_empty] at inside
  exact inside

abbrev nilCode : Link.Bytecode 1 := fun _ => .halt
abbrev endings := Branch.eitherCode nilCode HullRefresh.text_
abbrev lastChoice (pc : Label gate) : Fin (1+HullRefresh.len HullRefresh.text_) :=
  if pc=entry gate 2 then Link.left _ 0 else Link.right 1 HullRefresh.start
abbrev finishCode := Branch.switchCode (instruction gate) endings lastChoice
abbrev finishStart := Link.left (1+HullRefresh.len HullRefresh.text_) (entry gate 0)
abbrev finishProgram := standard finishCode finishStart
abbrev emptyExit := Link.right (Fintype.card (Pos gate)) (Link.left (HullRefresh.len HullRefresh.text_) (0 : Fin 1))
abbrev liftRefresh (pc : Fin (HullRefresh.len HullRefresh.text_)) := Link.right (Fintype.card (Pos gate)) (Link.right 1 pc)

private theorem gate_halt (A B : List Cell) (n : Memory) : instruction gate (entry gate (destination A B))=.halt := by
  by_cases eq : A=[] ∧ B=[]
  · simp only [destination,eq]; exact halt gate (b:=2) rfl rfl n
  · simp only [destination,eq,ite_false]; exact halt gate (b:=3) rfl rfl n

private theorem lift_code (pc : Fin (HullRefresh.len HullRefresh.text_)) :
    finishCode (liftRefresh pc)=Link.rename liftRefresh (HullRefresh.text_ pc) := by
  rw [finishCode,liftRefresh,Branch.switch_right,endings,Branch.either_right]
  cases HullRefresh.text_ pc <;> rfl

theorem finish_scan (m : Memory) {dir lh rh A B} (seen : List Point) (loc : Point → ℕ)
    (prior : HullRefresh.Roots m dir lh rh A B) (null : m.regs 2=.nil) (stable : HullRefresh.StableRows m.heap dir seen loc (A++B))
    (I : Inputs) (legal : I.Legal) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) (nd : (addresses A B).Nodup) :
    ∃ r : CallResult finishProgram.machine.State, finishProgram.evaluates ⟨finishStart,m.regs,m.heap⟩ r ∧
      r.output=(I.visible.filter fun p => decide (p∉seen)).map loc ∧ r.state.reg 9=.ptr dir ∧
      HullRefresh.Restored m.heap r.state.heap dir loc seen I lh rh A B ∧
      r.time≤60*(A.length+B.length)+18*I.visible.length+40 ∧ r.peak≤m.heap.keys.card+r.output.length := by
  obtain ⟨n,go,heap,zero,root⟩ := gate_roots m prior null
  have prefix_ := Branch.head endings lastChoice go (gate_halt A B n)
  change Trace (withCode finishCode) ⟨finishStart,m.regs,m.heap⟩
    ⟨Link.right _ (lastChoice (entry gate (destination A B))),n.regs,n.heap⟩ 7 (max m.heap.keys.card n.heap.keys.card) at prefix_
  have budget : max m.heap.keys.card n.heap.keys.card=m.heap.keys.card := by rw [heap,max_self]
  rw [budget] at prefix_
  by_cases empty : A=[] ∧ B=[]
  · have choice : lastChoice (entry gate (destination A B))=Link.left (HullRefresh.len HullRefresh.text_) 0 := by simp [lastChoice,destination,empty]
    have walk : Trace finishProgram.machine ⟨finishStart,m.regs,m.heap⟩ ⟨emptyExit,n.regs,n.heap⟩ 7 m.heap.keys.card := by
      simpa only [choice] using prefix_
    have done_ : finishCode emptyExit=.halt := by rw [finishCode,emptyExit,Branch.switch_right,endings,Branch.either_left]; rfl
    obtain ⟨c,time,peak⟩ := walk.call done_
    let last : finishProgram.machine.State := ⟨emptyExit,n.regs,n.heap⟩
    let r : CallResult finishProgram.machine.State := ⟨last,[],c.time,c.space⟩
    have ev : finishProgram.evaluates ⟨finishStart,m.regs,m.heap⟩ r := ⟨last,c,⟨[],by change Nodes finishProgram n.heap (n.regs 2) [] []; rw [zero]; exact Nodes.nil,by simp,rfl⟩,rfl,rfl⟩
    have empty_ : I.points=∅ := by simp [Inputs.points,←pa,←pb,empty.1,empty.2]
    have vis : I.visible=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have yes := upperVertices_subset _ (mem_upperChain.mp hp)
      simp [empty_] at yes
    have post : HullRefresh.Restored m.heap n.heap dir loc seen I lh rh A B :=
      ⟨heap ▸ prior.leftSource,heap ▸ prior.rightSource,heap ▸ rfl,by simp [vis],fun _ _ _ _ _ _ => heap ▸ rfl,fun _ _ _ _ => heap ▸ rfl⟩
    exact ⟨r,ev,by simp [r,vis],root,post,by change c.time≤_; omega,by simpa [r] using peak⟩
  · have ne : entry gate (3 : Fin 4)≠entry gate 2 := by
      intro eq
      have id := (Fintype.equivFin (Pos gate)).injective eq
      exact (by decide : (3 : Fin 4)≠2) (congrArg Sigma.fst id)
    have choice : lastChoice (entry gate (destination A B))=Link.right 1 HullRefresh.start := by simp [lastChoice,destination,empty,ne]
    have walk : Trace finishProgram.machine ⟨finishStart,m.regs,m.heap⟩
        (Link.liftState finishCode liftRefresh (⟨HullRefresh.start,n.regs,n.heap⟩ : HullRefresh.program.machine.State)) 7 m.heap.keys.card := by
      simpa only [choice,Link.liftState,liftRefresh] using prefix_
    have roots : HullRefresh.Roots n dir lh rh A B := ⟨root,heap ▸ prior.leftHeader,heap ▸ prior.rightHeader,
      heap ▸ prior.leftSource,heap ▸ prior.rightSource⟩
    have nonempty : I.points.Nonempty := by
      by_contra! e
      have both : I.left=[] ∧ I.right=[] := by simpa [Inputs.points] using e
      exact empty ⟨by simpa [←pa] using both.1,by simpa [←pb] using both.2⟩
    obtain ⟨r,ev,out,dr,post,time,peak⟩ := HullRefresh.run I legal seen loc A B n dir lh rh roots pa pb nd (heap ▸ stable)
      (visible_nonempty I nonempty)
    obtain ⟨v,valid,report,regs,he,clock,space⟩ := Branch.continueCall (cb:=finishStart) (lb:=finishStart) (rb:=finishStart)
      liftRefresh lift_code walk ev
    refine ⟨v,valid,report.trans out,?_,?_,by omega,?_⟩
    · rw [regs]; exact dr
    · rw [he,←heap]; exact post
    · rw [heap,←report] at peak; omega

theorem finish_run (m : Memory) {dir lh rh A B es} (prepared : Prepared m dir lh rh A B es)
    (I : Inputs) (legal : I.Legal) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) (nd : (addresses A B).Nodup) :
    ∃ r : CallResult finishProgram.machine.State, finishProgram.evaluates ⟨finishStart,m.regs,m.heap⟩ r ∧
      r.output=I.visible.map (locate es) ∧ r.state.reg 9=.ptr dir ∧
      HullRefresh.Restored m.heap r.state.heap dir (locate es) [] I lh rh A B ∧
      r.time≤60*(A.length+B.length)+18*I.visible.length+40 ∧ r.peak≤m.heap.keys.card+r.output.length := by
  simpa using finish_scan m [] (locate es) prepared.roots prepared.cursor.zero prepared.stable I legal pa pb nd

end DCH.Merger.Physical.SharedHandle.Creation
