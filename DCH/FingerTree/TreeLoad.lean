module

public import DCH.FingerTree.LinkProgram
import Mathlib.Tactic

/-! A single bounded-record program repeats level packing to obtain the root.
Its input is a nonempty linked level. Root recognition reads the next link.
No integer level lengths or heights are passed to the machine. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.Loader
open PointerMachine Flow BulkGroup
abbrev Stage := Fin 16

def mount (p : Pass.Stage) : Stage := ⟨p.val,by have := p.isLt; omega⟩

def blocks (b : Stage) : Flow.Block Stage :=
  let j (d : Fin 10) := mount d
  match b.val with
  | 0 => ⟨[],.equal 7 4 (j 9) (j 1)⟩
  | 1 => ⟨[.copy 7 1,.read 1 1 2,.read 2 1 3],.equal 3 4 (j 3) (j 2)⟩
  | 2 => ⟨[.read 3 1 0],.equal 0 4 (j 4) (j 3)⟩
  | 3 => ⟨[.clear 3]++Pass.arity2.install,.equal 8 4 (j 5) (j 6)⟩
  | 4 => ⟨Pass.arity3.install,.equal 8 4 (j 5) (j 6)⟩
  | 5 => ⟨connect true,.go (j 0)⟩
  | 6 => ⟨connect false,.go (j 0)⟩
  | 9 => ⟨[],.go 10⟩
  | 10 => ⟨[.copy 9 7],.equal 7 4 15 11⟩
  | 11 => ⟨[.read 7 1 0],.equal 0 4 12 13⟩
  | 12 => ⟨[.put ⟨7,2,7⟩],.go 15⟩
  | 13 => ⟨[.clear 8],.go 0⟩
  | _ => ⟨[],.stop⟩

def link : Flow.Link Pass.blocks blocks :=
  ⟨mount,by intro b; fin_cases b <;> rfl,by intro b; fin_cases b <;> first | rfl | trivial⟩

theorem pass (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : Pass.source m.heap xs)
    (len : 2 ≤ xs.length) (ptr : m.regs 7 = Pass.head xs) (null : m.regs 4 = .nil)
    (prev : m.regs 8 = .nil) :
    ∃ n : Memory, ∃ ps : List ℕ,
      Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 9) n)
        (27*ps.length+1) (m.heap.keys.card+ps.length) ∧ n.heap.keys.card = m.heap.keys.card+ps.length ∧
      ps.Nodup ∧ Pass.source n.heap ps ∧ n.regs 9 = Pass.head ps ∧ n.regs 4 = .nil ∧
      2*ps.length ≤ xs.length ∧ xs.length ≤ 3*ps.length := by
  obtain ⟨n,ps,w,size,uniq',_,s,_,_,lo,hi,c4,c9⟩ := Pass.walkLevel m xs uniq ready (Or.inr len) ptr
    null none prev (by simp) (by simp)
  have pos : ps ≠ [] := by
    intro h
    have z : xs = [] := by simpa [h] using hi
    simp [z] at len
  refine ⟨n,ps,link.trace w,size,uniq',s,?_,c4,lo,hi⟩
  cases ps <;> simp_all

/-- The height-reduction controller returns a live root with a self-parent
and no horizontal successor. All allocations, including transient states,
fit in an additive n-1 records above the initial linked level. -/
theorem load (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : Pass.source m.heap xs)
    (ptr : m.regs 9 = Pass.head xs) (null : m.regs 4 = .nil) (nonempty : xs ≠ []) :
    ∃ n : Memory, ∃ a v, Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 10) m)
      (Flow.state blocks (entry blocks 15) n) (35*xs.length) (m.heap.keys.card+(xs.length-1)) ∧
      n.regs 7 = .ptr a ∧ n.heap.lookup a = some v ∧ v 2 = .ptr a ∧ v 1 = .nil := by
  match xs with
  | [] => contradiction
  | a::tail =>
    let start : Memory := {m with regs := Function.update m.regs 7 (.ptr a)}
    have begin_ := block blocks (b := 10) (dst := 11) (m := m) (n := start)
      (by simp [blocks,runOps,Op.apply,start,ptr,Pass.head])
      (by simp [blocks,Flow.Jump.target,start,Function.update,null])
    obtain ⟨⟨v,hv,hnext⟩,rest⟩ := ready
    let test : Memory := {start with regs := Function.update start.regs 0 (Pass.head tail)}
    have scan : runOps start (blocks 11).ops = some test := by
      simp [blocks,runOps,Op.apply,start,test,Function.update,hv,hnext]
    cases htail : tail with
    | nil =>
      subst_vars
      have checked := block blocks (dst := 12) scan (by simp [blocks,Flow.Jump.target,test,start,Function.update,null,Pass.head])
      let final : Memory := {test with heap := m.heap.insert a (Function.update v 2 (.ptr a))}
      have done_ := block blocks (b := 12) (dst := 15) (m := test) (n := final)
        (by simp [blocks,runOps,Op.apply,change,test,start,Function.update,hv,final]) rfl
      refine ⟨final,a,Function.update v 2 (.ptr a),((begin_.then_ checked).then_ done_).weaken (by change 6 ≤ 35; decide) ?_,
        by simp [final,start,test],by simp [final],by simp,by simpa [Pass.head] using hnext⟩
      simp [blocks,Op.allocations,start,test]
    | cons b tail =>
      subst_vars
      have checked := block blocks (dst := 13) scan (by simp [blocks,Flow.Jump.target,test,start,Function.update,null,Pass.head])
      let init : Memory := {test with regs := Function.update test.regs 8 .nil}
      have initSeg := block blocks (b := 13) (dst := 0) (m := test) (n := init) rfl rfl
      have h0 : init.regs 7 = Pass.head (a::b::tail) := by simp [init,test,start,Function.update,Pass.head]
      have h4 : init.regs 4 = .nil := by simp [init,test,start,Function.update,null]
      obtain ⟨r,ps,w,size,uq,src,r9,r4,lo,hi⟩ := pass init (a::b::tail) uniq ⟨⟨v,hv,hnext⟩,rest⟩
        (by simp) h0 h4 (by simp [init])
      have pos : ps ≠ [] := fun h => by simp [h] at hi
      obtain ⟨n,u,rec,sub,out,hv',back,nil⟩ := load r ps uq src r9 r4 pos
      have again := block blocks (b := 9) (dst := 10) (m := r) (n := r) rfl rfl
      have seq := (((((begin_.then_ checked).then_ initSeg).then_ w).then_ again).then_ sub)
      simp only [List.length_cons] at lo hi ⊢
      have nonzero := List.length_pos_iff.mpr pos
      refine ⟨n,u,rec,seq.weaken ?_ ?_,out,hv',back,nil⟩
      · change 2+2+2+(27*ps.length+1)+1+35*ps.length ≤ _
        omega
      · simp [blocks,Op.allocations,init,start,test] at size ⊢
        omega
termination_by xs.length
decreasing_by
  simp_all only [List.length_cons]
  omega

/-- The root call includes the case of the empty input level. -/
theorem load_call (m : Memory) (xs : List ℕ) (uniq : xs.Nodup) (ready : Pass.source m.heap xs)
    (ptr : m.regs 9 = Pass.head xs) (null : m.regs 4 = .nil) :
    ∃ n : Memory, ∃ call : (Flow.machine blocks).Call (Flow.state blocks (entry blocks 10) m)
      (Flow.state blocks (entry blocks 15) n), call.time ≤ 35*xs.length+2 ∧
      call.space ≤ m.heap.keys.card+(xs.length-1) ∧
      (if xs.isEmpty then n.regs 7 = .nil else
        ∃ a v, n.regs 7 = .ptr a ∧ n.heap.lookup a = some v ∧ v 2 = .ptr a ∧ v 1 = .nil) := by
  by_cases empty : xs = []
  · subst xs
    let z : Memory := {m with regs := Function.update m.regs 7 .nil}
    have step := block blocks (b := 10) (dst := 15) (m := m) (n := z)
      (by simp [blocks,runOps,Op.apply,z,ptr,Pass.head])
      (by simp [blocks,Flow.Jump.target,z,Function.update,null])
    obtain ⟨c,ht,hs⟩ := step.call (halt blocks (b := 15) rfl rfl z)
    exact ⟨z,c,ht,by simpa [blocks,Op.allocations] using hs,by simp [z]⟩
  · obtain ⟨n,a,v,w,p,h,b,k⟩ := load m xs uniq ready ptr null empty
    obtain ⟨c,ht,hs⟩ := w.call (halt blocks (b := 15) rfl rfl n)
    exact ⟨n,c,by omega,hs,by simpa [empty] using (show ∃ u r, n.regs 7 = .ptr u ∧ n.heap.lookup u = some r ∧
      r 2 = .ptr u ∧ r 1 = .nil from ⟨a,v,p,h,b,k⟩)⟩

end DCH.FingerTree.Code.Loader
