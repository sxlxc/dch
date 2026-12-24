module

public import DCH.FingerTree.TreeLoad
import Mathlib.Tactic

/-! Compose leaf initialization and all levels of bulk loading in one
primitive pointer-machine trace, starting with only the input-list head. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.HeapBuild
open PointerMachine Flow BulkGroup

abbrev Stage := Fin 22
def treeStage (b : Loader.Stage) : Stage := ⟨b.val,by have := b.isLt; omega⟩
def leafStage (b : Fin 4) : Stage := ⟨b.val+16,by have := b.isLt; omega⟩

def Jump.rename {A B : Type} (f : A → B) : Flow.Jump A → Flow.Jump B
  | .stop => .stop
  | .go b => .go (f b)
  | .equal x y l r => .equal x y (f l) (f r)
  | .less x y l r => .less x y (f l) (f r)

def lift {A B : Type} (f : A → B) (b : Flow.Block A) : Flow.Block B := ⟨b.ops,Jump.rename f b.jump⟩

def blocks (s : Stage) : Flow.Block Stage :=
  if h : s.val < 16 then lift treeStage (Loader.blocks ⟨s.val,h⟩)
  else match s.val with
  | 16 => lift leafStage (Leaves.blocks 0)
  | 17 => lift leafStage (Leaves.blocks 1)
  | 18 => lift leafStage (Leaves.blocks 2)
  | 19 => ⟨[],.go 21⟩
  | 20 => ⟨[.copy 0 9],.go 16⟩
  | _ => ⟨[.clear 4],.go 10⟩

def leavesLink : Flow.Link Leaves.blocks blocks :=
  ⟨leafStage,by intro b; fin_cases b <;> rfl,by intro b; fin_cases b <;> first | rfl | trivial⟩

def treeLink : Flow.Link Loader.blocks blocks :=
  ⟨treeStage,by intro b; fin_cases b <;> rfl,by intro b; fin_cases b <;> first | rfl | trivial⟩

theorem head_eq (xs : List Leaves.Input) : Leaves.head xs = Pass.head (xs.map Prod.fst) := by
  cases xs <;> rfl

theorem asSource (xs : List Leaves.Input) (m : Storage) (prev : Word) (h : Leaves.linked m prev xs) :
    Pass.source m (xs.map Prod.fst) := by
  induction xs generalizing prev with
  | nil => trivial
  | cons entry xs ih =>
    obtain ⟨a,k⟩ := entry
    obtain ⟨ha,tail⟩ := h
    exact ⟨⟨_,ha,head_eq xs⟩,ih (.ptr a) tail⟩

/-- Prepare the input leaves, pack all levels, and return the root pointer in
register seven. The input records are reused. The only initial register
assumption is the head pointer in register zero. -/
theorem build (xs : List Leaves.Input) (m : Memory) (uniq : (xs.map Prod.fst).Nodup)
    (input : Leaves.chain m.heap xs) (ptr : m.regs 0 = Leaves.head xs) :
    ∃ n : Memory, ∃ c : (Flow.machine blocks).Call (Flow.state blocks (entry blocks 20) m)
      (Flow.state blocks (entry blocks 15) n), c.time ≤ 47*xs.length+11 ∧
      c.space ≤ m.heap.keys.card+(xs.length-1) ∧
      (if xs.isEmpty then n.regs 7 = .nil else
        ∃ a v, n.regs 7 = .ptr a ∧ n.heap.lookup a = some v ∧ v 2 = .ptr a ∧ v 1 = .nil) := by
  let copied : Memory := {m with regs := Function.update m.regs 9 (m.regs 0)}
  let zeroed : Memory := {copied with regs := Function.update (Function.update copied.regs 1 .nil) 5 .nil}
  have save := block blocks (b := 20) (dst := 16) (m := m) (n := copied) rfl rfl
  have clear := block Leaves.blocks (b := 0) (dst := 1) (m := copied) (n := zeroed) rfl rfl
  obtain ⟨z,walk,chain,_,_,reg9,keys⟩ := Leaves.loop xs uniq zeroed .nil
    (by simpa [zeroed,copied] using ptr) (by simp [zeroed]) (by simp [zeroed]) input
  have leaves := leavesLink.trace (clear.then_ walk)
  let prep : Memory := {z with regs := Function.update z.regs 4 .nil}
  have continue_ := block blocks (b := 19) (dst := 21) (m := z) (n := z) rfl rfl
  have init := block blocks (b := 21) (dst := 10) (m := z) (n := prep) rfl rfl
  have prefixWalk := ((save.then_ leaves).then_ continue_).then_ init
  have keycount : prep.heap.keys.card = m.heap.keys.card := congrArg Finset.card keys
  have head : prep.regs 9 = Pass.head (xs.map Prod.fst) := by
    simp [prep,reg9,zeroed,copied,ptr,head_eq]
  have null : prep.regs 4 = .nil := by simp [prep]
  have prefixBound : Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 20) m)
      (Flow.state blocks (entry blocks 10) prep) (12*xs.length+9) m.heap.keys.card := by
    apply prefixWalk.weaken
    · change 2+(3+(12*xs.length+1))+1+2 ≤ _
      omega
    · change max (max (max (m.heap.keys.card+0) (max (m.heap.keys.card+0) m.heap.keys.card)) (z.heap.keys.card+0)) (z.heap.keys.card+0) ≤ _
      simpa [prep] using keycount.le
  by_cases empty : xs = []
  · subst xs
    let n : Memory := {prep with regs := Function.update prep.regs 7 .nil}
    have h := block Loader.blocks (b := 10) (dst := 15) (m := prep) (n := n)
      (by simp [Loader.blocks,runOps,Op.apply,n,head,Pass.head])
      (by simp [Loader.blocks,Flow.Jump.target,n,Function.update,null])
    have route : Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 10) prep)
        (Flow.state blocks (entry blocks 15) n) 2 prep.heap.keys.card := by
      have trace := treeLink.trace h
      change Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 10) prep) (Flow.state blocks (entry blocks 15) n) 2 (prep.heap.keys.card+0) at trace
      simpa using trace
    obtain ⟨c,ht,hs⟩ := (prefixBound.then_ route).call (halt blocks (b := 15) rfl rfl n)
    refine ⟨n,c,by simpa using ht,?_,by simp [n]⟩
    simpa [keycount] using hs
  · have nonempty : xs.map Prod.fst ≠ [] := by simpa using empty
    obtain ⟨n,a,v,w,reg,rec,back,link⟩ := Loader.load prep (xs.map Prod.fst) uniq
      (asSource xs prep.heap .nil chain) head null nonempty
    have route : Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 10) prep)
        (Flow.state blocks (entry blocks 15) n) (35*(xs.map Prod.fst).length)
        (prep.heap.keys.card+((xs.map Prod.fst).length-1)) := treeLink.trace w
    obtain ⟨c,ht,hs⟩ := (prefixBound.then_ route).call (halt blocks (b := 15) rfl rfl n)
    refine ⟨n,c,?_,by simpa [keycount] using hs,?_⟩
    · simp only [List.length_map] at ht
      omega
    · simpa [empty] using (show ∃ u r, n.regs 7 = .ptr u ∧ n.heap.lookup u = some r ∧ r 2 = .ptr u ∧ r 1 = .nil
        from ⟨a,v,reg,rec,back,link⟩)

end DCH.FingerTree.Code.HeapBuild
