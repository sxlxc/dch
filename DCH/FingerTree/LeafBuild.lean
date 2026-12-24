module

public import DCH.FingerTree.UpdateProgram
import Mathlib.Tactic

/-! The initial pass of bulk loading. A physical loop turns the supplied
ordered list of reusable records into the bottom level of the tree, sets
both links and both keys of every leaf, and retains the last leaf pointer. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.Leaves
open PointerMachine Flow

abbrev Input := ℕ × ℝ

def head : List Input → Word | [] => .nil | (a,_)::_ => .ptr a

def last (prev : Word) : List Input → Word | [] => prev | (a,_)::xs => last (.ptr a) xs

def chain (m : Storage) : List Input → Prop
  | [] => True
  | (a,k)::xs => (∃ v, m.lookup a = some v ∧ v 1 = head xs ∧ v 7 = .scalar k) ∧ chain m xs

def shape (prev : Word) (a : ℕ) (next : Word) (k : ℝ) (j : Fin 9) : Word :=
  match j.val with | 0 => prev | 1 => next | 2 => .ptr a | 7 | 8 => .scalar k | _ => .nil

def linked (m : Storage) (prev : Word) : List Input → Prop
  | [] => True
  | (a,k)::xs => m.lookup a = some (shape prev a (head xs) k) ∧ linked m (.ptr a) xs

def leafOps : List Op :=
  [.read 0 7 4,.put ⟨0,8,4⟩,.put ⟨0,0,1⟩,.put ⟨0,2,0⟩,.put ⟨0,3,5⟩,.put ⟨0,4,5⟩,
    .put ⟨0,5,5⟩,.put ⟨0,6,5⟩,.copy 0 1,.read 0 1 0]

def blocks (b : Fin 4) : Flow.Block (Fin 4) :=
  match b.val with
  | 0 => ⟨[.clear 1,.clear 5],.go 1⟩
  | 1 => ⟨[],.equal 0 5 3 2⟩
  | 2 => ⟨leafOps,.go 1⟩
  | _ => ⟨[],.stop⟩

theorem chain_congr (xs : List Input) (m n : Storage)
    (eq : ∀ a ∈ xs.map Prod.fst, n.lookup a = m.lookup a) (h : chain m xs) : chain n xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨a,k⟩ := x
    obtain ⟨⟨v,hv,h1,h7⟩,tail⟩ := h
    exact ⟨⟨v,(eq a (by simp)).trans hv,h1,h7⟩,ih (fun z hz => eq z (by simp [hz])) tail⟩

theorem install (m : Memory) (a : ℕ) (prev next : Word) (k : ℝ) (v : Fin 9 → Word)
    (h0 : m.regs 0 = .ptr a) (h1 : m.regs 1 = prev) (h5 : m.regs 5 = .nil)
    (hv : m.heap.lookup a = some v) (v1 : v 1 = next) (v7 : v 7 = .scalar k) :
    ∃ n, runOps m leafOps = some n ∧ n.regs 0 = next ∧ n.regs 1 = .ptr a ∧ n.regs 5 = .nil ∧ n.regs 9 = m.regs 9 ∧
      n.heap.lookup a = some (shape prev a next k) ∧ n.heap.keys = m.heap.keys ∧
      ∀ u ≠ a, n.heap.lookup u = m.heap.lookup u := by
  let w := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update v 8 (.scalar k)) 0 prev) 2 (.ptr a)) 3 .nil) 4 .nil) 5 .nil) 6 .nil
  have ws : w = shape prev a next k := by
    funext f
    fin_cases f <;> simp [w,shape,Function.update,v1,v7]
  let reg := Function.update (Function.update (Function.update m.regs 4 (.scalar k)) 1 (.ptr a)) 0 next
  let new := m.heap.insert a w
  refine ⟨⟨reg,new⟩,?_,by simp [reg],by simp [reg],by simp [reg,h5],by simp [reg],by simp [new,ws],?_,?_⟩
  · simp [leafOps,runOps,Op.apply,change,h0,h1,h5,hv,v1,v7,reg,new,w,Function.update]
  · rw [show new.keys = insert a m.heap.keys from insertKeys ..]
    exact Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hv)
  · exact fun u hu => Finmap.lookup_insert_of_ne _ hu

theorem loop (xs : List Input) (uniq : (xs.map Prod.fst).Nodup) (m : Memory) (prev : Word)
    (cur : m.regs 0 = head xs) (saved : m.regs 1 = prev) (null : m.regs 5 = .nil) (input : chain m.heap xs) :
    ∃ n : Memory, Trace (Flow.machine blocks) (Flow.state blocks (entry blocks 1) m) (Flow.state blocks (entry blocks 3) n)
        (12*xs.length+1) m.heap.keys.card ∧ linked n.heap prev xs ∧ n.regs 1 = last prev xs ∧
      (∀ u ∉ xs.map Prod.fst, n.heap.lookup u = m.heap.lookup u) ∧
      n.regs 9 = m.regs 9 ∧ n.heap.keys = m.heap.keys := by
  induction xs generalizing m prev with
  | nil =>
    have w := block blocks (b := 1) (dst := 3) (m := m) (n := m) rfl
      (by change some (if m.regs 0 = m.regs 5 then _ else _) = _; rw [cur,null]; rfl)
    exact ⟨m,by simpa [blocks] using w,True.intro,saved,(fun _ _ => rfl),rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,k⟩ := x
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp uniq
    obtain ⟨⟨v,hv,v1,v7⟩,tail⟩ := input
    have check := block blocks (b := 1) (dst := 2) (m := m) (n := m) rfl
      (by change some (if m.regs 0 = m.regs 5 then _ else _) = _; rw [cur,null]; rfl)
    obtain ⟨n,run,n0,n1,n5,n9,hn,keys,keep⟩ := install m a prev (head xs) k v cur saved null hv v1 v7
    have edit := block blocks (b := 2) (dst := 1) run rfl
    have space : n.heap.keys.card = m.heap.keys.card := congrArg Finset.card keys
    have ready := chain_congr xs m.heap n.heap
      (fun u hu => keep u (fun eq => absent (eq ▸ hu))) tail
    obtain ⟨z,walk,correct,final,frame,reg9,kz⟩ := ih nodup n (.ptr a) n0 n1 n5 ready
    refine ⟨z,?_,⟨(frame a absent).trans hn,correct⟩,final,?_,reg9.trans n9,kz.trans keys⟩
    · have full := (check.then_ edit).then_ walk
      simpa [blocks,leafOps,Op.allocations,space,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using full
    · intro u hu
      have hx : u ≠ a ∧ u ∉ xs.map Prod.fst := by simpa using hu
      exact (frame u hx.2).trans (keep u hx.1)

/-- From the input cursor alone, prepare every leaf in place. The heap size
at every intermediate state is at most its original size. The output is a
doubly linked level with cleared child slots and accurate comparison keys. -/
theorem buildLeaves (xs : List Input) (uniq : (xs.map Prod.fst).Nodup) (m : Memory)
    (cur : m.regs 0 = head xs) (input : chain m.heap xs) : ∃ n : Memory,
    ∃ call : (Flow.machine blocks).Call (Flow.state blocks (entry blocks 0) m) (Flow.state blocks (entry blocks 3) n),
      call.time ≤ 12*xs.length+4 ∧ call.space ≤ m.heap.keys.card ∧ linked n.heap .nil xs ∧
      n.regs 1 = last .nil xs ∧ ∀ u ∉ xs.map Prod.fst, n.heap.lookup u = m.heap.lookup u := by
  let reg := Function.update (Function.update m.regs 1 .nil) 5 .nil
  let n : Memory := ⟨reg,m.heap⟩
  have start := block blocks (b := 0) (dst := 1) (m := m) (n := n) rfl rfl
  obtain ⟨z,walk,h,f,keep,_,_⟩ := loop xs uniq n .nil (by simpa [n,reg] using cur)
    (by simp [n,reg]) (by simp [n,reg]) input
  obtain ⟨c,ht,hs⟩ := (start.then_ walk).call (halt blocks (b := 3) rfl rfl z)
  refine ⟨z,c,ht.trans ?_,by simpa [n,blocks,Op.allocations] using hs,h,f,keep⟩
  change 3+(12*xs.length+1) ≤ 12*xs.length+4
  omega

end DCH.FingerTree.Code.Leaves
