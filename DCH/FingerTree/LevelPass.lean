module

public import DCH.FingerTree.LevelBuild
import Mathlib.Tactic

/-! A fixed controller for the bulk-loader's pairing rule. It discovers the
end of a level from links, assigns a final triple when appropriate and writes
the new level under the same program at every parent group. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.BulkGroup.Pass
open PointerMachine Flow
abbrev Stage := Fin 10

def arity2 := Batch.pair 0 0
def arity3 := Batch.triple 0 0 0

def blocks (b : Stage) : Flow.Block Stage :=
  match b.val with
  | 0 => ⟨[],.equal 7 4 9 1⟩
  | 1 => ⟨[.copy 7 1,.read 1 1 2,.read 2 1 3],.equal 3 4 3 2⟩
  | 2 => ⟨[.read 3 1 0],.equal 0 4 4 3⟩
  | 3 => ⟨[.clear 3]++arity2.install,.equal 8 4 5 6⟩
  | 4 => ⟨arity3.install,.equal 8 4 5 6⟩
  | 5 => ⟨connect true,.go 0⟩
  | 6 => ⟨connect false,.go 0⟩
  | _ => ⟨[],.stop⟩

def nextStage (p : Option ℕ) : Stage := if p.isNone then 5 else 6

theorem writeGroup (m : Memory) (b : Batch) (ok : Ready m b) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil) (null : m.regs 4 = .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list)
    (base : Memory) (atStage : Stage) (pre : List Op)
    (printed : (blocks atStage).ops = pre++b.install)
    (branching : (blocks atStage).jump = .equal 8 4 5 6) (prepared : runOps base pre = some m)
    (time : (blocks atStage).ops.length ≤ 15) (allocs : ((blocks atStage).ops.map Op.allocations).sum ≤ 1) :
    ∃ n, Trace (Flow.machine blocks) (Flow.state blocks (entry blocks atStage) base) (Flow.state blocks (entry blocks 0) n)
        20 (base.heap.keys.card+1) ∧ n.regs 8 = .ptr m.fresh ∧ n.regs 7 = ok.record b.last 1 ∧
      n.regs 4 = .nil ∧ n.regs 9 = (if prev.isNone then .ptr m.fresh else m.regs 9) ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (ok.record b.first 7) (ok.record b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (ok.record a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      (∀ q ∈ prev, ∀ f ≠ (1 : Fin 9), read n.heap q f = read m.heap q f) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  obtain ⟨z,rz,z4,z9,prop⟩  := buildStateFields m b ok unique prev prev_ok prev_live separate
  have rfull : (runOps m b.install).bind (runOps · (connect prev.isNone)) = some z := by
    rw [←run_append]; exact rz
  cases hmid : runOps m b.install with
  | none => simp [hmid] at rfull
  | some t =>
    have rend : runOps t (connect prev.isNone) = some z := by simpa [hmid] using rfull
    obtain ⟨t',rt,_,keep8,_,keep4,_,ks,_⟩ := updateFamily m b ok unique
    have eq : t' = t := Option.some.inj (rt.symm.trans hmid)
    subst t'
    have hit : (blocks atStage).jump.target t = some (nextStage prev) := by
      rw [branching]
      cases prev <;> simp [Flow.Jump.target,nextStage,keep8,keep4,prev_ok,null]
    have rf : runOps base (blocks atStage).ops = some t := by
      rw [printed,run_append,prepared]; exact hmid
    have one := block blocks rf hit
    have rc : runOps t (blocks (nextStage prev)).ops = some z := by cases prev <;> exact rend
    have two := block blocks (dst := 0) rc (by cases prev <;> rfl)
    have w := one.then_ two
    have initBound : t.heap.keys.card ≤ base.heap.keys.card+1 := by
      have finish := one
      have endBound {M : PointerMachine} {s t : M.State} {k p} (h : Trace M s t k p) : t.heap.keys.card ≤ p := by
        induction h with
        | refl => rfl
        | step _ _ ih => exact ih.trans (le_max_right ..)
        | weaken _ _ hp ih => exact ih.trans hp
      exact (endBound finish).trans (Nat.add_le_add_left allocs _)
    have count : (blocks (nextStage prev)).ops.length = 2 := by cases prev <;> rfl
    have space : ((blocks (nextStage prev)).ops.map Op.allocations).sum = 0 := by cases prev <;> rfl
    refine ⟨z,w.weaken ?_ ?_,prop.1,prop.2.1,z4.trans null,z9,prop.2.2⟩
    · rw [count]; omega
    · rw [space,Nat.add_zero]
      exact max_le (Nat.add_le_add_left allocs _) initBound

/-- The first three children, if present, are identified by physical next
links. Four consecutive nodes force a pair. Exactly three make a triple. -/
structure ReadyInput (m : Memory) (b : Batch) (next : Word) where
  records : ℕ → Fin 9 → Word
  live : ∀ a ∈ b.cs.list, m.heap.lookup a = some (records a)
  cursor : m.regs 7 = .ptr b.first
  links : match b with
    | .pair a c => records a 1 = .ptr c ∧ records c 1 = next ∧
        (next = .nil ∨ ∃ third fourth v, next = .ptr third ∧ m.heap.lookup third = some v ∧ v 1 = .ptr fourth)
    | .triple a c d => records a 1 = .ptr c ∧ records c 1 = .ptr d ∧ records d 1 = .nil ∧ next = .nil

theorem decode (m : Memory) (b : Batch) (ic : ReadyInput m b tail) (null : m.regs 4 = .nil) :
    ∃ h : Memory × Memory × Stage × List Op,
      h.2.1.heap = m.heap ∧ h.1.heap = m.heap ∧ h.2.1.regs 8 = m.regs 8 ∧ h.2.1.regs 9 = m.regs 9 ∧
      h.2.1.regs 4 = .nil ∧
      (∀ j : Fin 4, h.2.1.regs ⟨j.val+1,by omega⟩ = ((b.cs.list[j.val]?).map Word.ptr).getD .nil) ∧
      (blocks h.2.2.1).ops = h.2.2.2++b.install ∧ (blocks h.2.2.1).jump = .equal 8 4 5 6 ∧
      runOps h.1 h.2.2.2 = some h.2.1 ∧ (blocks h.2.2.1).ops.length ≤ 15 ∧
      ((blocks h.2.2.1).ops.map Op.allocations).sum ≤ 1 ∧
      Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m)
        (Flow.state blocks (entry blocks h.2.2.1) h.1) 7 m.heap.keys.card := by
  have init := block blocks (b := 0) (dst := 1) (m := m) (n := m) rfl
    (by simp [blocks,Flow.Jump.target,ic.cursor,null])
  obtain ⟨rec,live,ptr,links⟩ := ic
  cases b with
  | pair a c =>
    obtain ⟨la,lc,ends⟩ := links
    have ha := live a (by simp [Batch.cs,Children.list])
    have hc := live c (by simp [Batch.cs,Children.list])
    let r := Function.update (Function.update (Function.update m.regs 1 (.ptr a)) 2 (.ptr c)) 3 tail
    let t : Memory := ⟨r,m.heap⟩
    have rt : runOps m (blocks 1).ops = some t := by
      simp [blocks,runOps,Op.apply,ptr,Batch.first,ha,hc,la,lc,t,r,Function.update]
    rcases ends with rfl|⟨third,fourth,v,ht,hv,hnext⟩
    · let u : Memory := ⟨Function.update t.regs 3 .nil,t.heap⟩
      have test := block blocks (dst := 3) rt (by simp [blocks,Flow.Jump.target,t,r,Function.update,null])
      refine ⟨(t,u,3,[.clear 3]),rfl,rfl,by simp [u,t,r,Function.update],by simp [u,t,r,Function.update],
        by simp [u,t,r,Function.update,null],?_,rfl,rfl,rfl,by dsimp only; decide,by dsimp only; decide,?_⟩
      · intro j; fin_cases j <;> simp [u,t,r,Function.update,Batch.cs,Children.list,null]
      · exact (init.then_ test).weaken (by norm_num [blocks]) (by simp [blocks,Op.allocations])
    · let s : Memory := ⟨Function.update t.regs 0 (.ptr fourth),t.heap⟩
      let u : Memory := ⟨Function.update s.regs 3 .nil,s.heap⟩
      have test := block blocks (dst := 2) rt (by simp [blocks,Flow.Jump.target,t,r,Function.update,null,ht])
      have next : runOps t (blocks 2).ops = some s := by simp [blocks,runOps,Op.apply,t,r,Function.update,ht,hv,hnext,s]
      have branch := block blocks (dst := 3) next (by simp [blocks,Flow.Jump.target,s,t,r,Function.update,null])
      refine ⟨(s,u,3,[.clear 3]),rfl,rfl,by simp [u,s,t,r,Function.update],by simp [u,s,t,r,Function.update],
        by simp [u,s,t,r,Function.update,null],?_,rfl,rfl,rfl,by dsimp only; decide,by dsimp only; decide,?_⟩
      · intro j; fin_cases j <;> simp [u,s,t,r,Function.update,Batch.cs,Children.list,null]
      · exact ((init.then_ test).then_ branch).weaken (by norm_num [blocks]) (by simp [blocks,Op.allocations,t])
  | triple a c d =>
    obtain ⟨la,lc,ld,ht⟩ := links
    have ha := live a (by simp [Batch.cs,Children.list])
    have hc := live c (by simp [Batch.cs,Children.list])
    have hd := live d (by simp [Batch.cs,Children.list])
    let r := Function.update (Function.update (Function.update m.regs 1 (.ptr a)) 2 (.ptr c)) 3 (.ptr d)
    let t : Memory := ⟨r,m.heap⟩
    have rt : runOps m (blocks 1).ops = some t := by
      simp [blocks,runOps,Op.apply,ptr,Batch.first,ha,hc,la,lc,t,r,Function.update]
    let s : Memory := ⟨Function.update t.regs 0 .nil,t.heap⟩
    have test := block blocks (dst := 2) rt (by simp [blocks,Flow.Jump.target,t,r,Function.update,null])
    have next : runOps t (blocks 2).ops = some s := by simp [blocks,runOps,Op.apply,t,r,Function.update,hd,ld,s]
    have branch := block blocks (dst := 4) next (by simp [blocks,Flow.Jump.target,s,t,r,Function.update,null])
    refine ⟨(s,s,4,[]),rfl,rfl,by simp [s,t,r,Function.update],by simp [s,t,r,Function.update],
      by simp [s,t,r,Function.update,null],?_,rfl,rfl,rfl,by dsimp only; decide,by dsimp only; decide,?_⟩
    · intro j; fin_cases j <;> simp [s,t,r,Function.update,Batch.cs,Children.list,null]
    · exact ((init.then_ test).then_ branch).weaken (by norm_num [blocks]) (by simp [blocks,Op.allocations,t])

theorem roundFields (m : Memory) (b : Batch) (input : ReadyInput m b tail) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil) (null : m.regs 4 = .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list) :
    ∃ n, Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 0) n)
        27 (m.heap.keys.card+1) ∧ n.regs 8 = .ptr m.fresh ∧ n.regs 7 = tail ∧ n.regs 4 = .nil ∧
      n.regs 9 = (if prev.isNone then .ptr m.fresh else m.regs 9) ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (input.records b.first 7) (input.records b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (input.records a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      (∀ q ∈ prev, ∀ f ≠ (1 : Fin 9), read n.heap q f = read m.heap q f) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  obtain ⟨⟨base,u,stage,pre⟩,um,bm,u8,u9,u4,regs,ops,jmp,prepared,ht,ha,walk⟩ := decode m b input null
  dsimp only at um bm u8 u9 u4
  have same : u.fresh = m.fresh := congrArg (fun h : Storage => h.keys.sup Nat.succ) um
  let ok : Ready u b := ⟨input.records,fun a h => (congrArg (Finmap.lookup a) um).trans (input.live a h),regs⟩
  have prevPtr : u.regs 8 = (prev.map Word.ptr).getD .nil := u8.trans prev_ok
  have live : ∀ q ∈ prev, (u.heap.lookup q).isSome := fun q h => um ▸ prev_live q h
  obtain ⟨n,step,n8,n7,n4,n9,keys,parent,children,neighbors,otherPrev,frame⟩ :=
    writeGroup u b ok unique prev prevPtr u4 live separate base stage pre ops jmp prepared ht ha
  have next : input.records b.last 1 = tail := by
    have links := input.links
    cases b with
    | pair a b => exact links.2.1
    | triple a b c => exact links.2.2.1.trans links.2.2.2.symm
  refine ⟨n,(walk.then_ step).weaken le_rfl ?_,n8.trans (congrArg Word.ptr same),n7.trans next,n4,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [bm]; omega
  · simpa [same,u9] using n9
  · simpa [same,um] using keys
  · change n.heap.lookup u.fresh = some (root (u.regs 8) b.cs (input.records b.first 7) (input.records b.last 8)) at parent
    rw [same,u8] at parent
    exact parent
  · simpa [same,ok] using children
  · simpa [same] using neighbors
  · simpa [um] using otherPrev
  · simpa [same,um] using frame

theorem round (m : Memory) (b : Batch) (input : ReadyInput m b tail) (unique : b.cs.list.Nodup)
    (prev : Option ℕ) (prev_ok : m.regs 8 = (prev.map Word.ptr).getD .nil) (null : m.regs 4 = .nil)
    (prev_live : ∀ q ∈ prev, (m.heap.lookup q).isSome) (separate : ∀ q ∈ prev, q ∉ b.cs.list) :
    ∃ n, Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 0) n)
        27 (m.heap.keys.card+1) ∧ n.regs 8 = .ptr m.fresh ∧ n.regs 7 = tail ∧ n.regs 4 = .nil ∧
      n.regs 9 = (if prev.isNone then .ptr m.fresh else m.regs 9) ∧
      n.heap.keys = insert m.fresh m.heap.keys ∧
      n.heap.lookup m.fresh = some (root (m.regs 8) b.cs (input.records b.first 7) (input.records b.last 8)) ∧
      (∀ a ∈ b.cs.list, n.heap.lookup a = some (Function.update (input.records a) 2 (.ptr m.fresh))) ∧
      (∀ q ∈ prev, read n.heap q 1 = some (.ptr m.fresh)) ∧
      ∀ u ∉ m.fresh :: b.cs.list, some u ≠ prev → n.heap.lookup u = m.heap.lookup u := by
  obtain ⟨n,w,a,c,d,h,k,p,ch,pr,_,out⟩ := roundFields m b input unique prev prev_ok null prev_live separate
  exact ⟨n,w,a,c,d,h,k,p,ch,pr,out⟩

end DCH.FingerTree.Code.BulkGroup.Pass
