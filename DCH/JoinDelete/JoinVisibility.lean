module

public import DCH.JoinDelete.BaseRecords
public import DCH.Machine.Routine
public import DCH.Merger.Machine.SpliceFields
import Mathlib.Tactic

/-! Physical root-visibility maintenance during Join (§3.2). Given the two
old root chains and the new one, three sequential scans first clear the old
flags and then set exactly the new ones on the stable point records. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinVisibility
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger.Physical
open Merger.Physical.SourceSplice (setField set_keys)
open scoped Classical

private def sweep (on_ : Bool) (h : Storage) (xs : List Cell) : Storage :=
  xs.foldl (fun heap c => setField heap c.base 4 (flag c.base on_)) h

private theorem sweep_keys (on_ : Bool) (h : Storage) (xs : List Cell) :
    (sweep on_ h xs).keys = h.keys := by
  induction xs generalizing h with
  | nil => rfl
  | cons c cs ih => exact (ih _).trans (set_keys ..)

private theorem lookup_set (on_ : Bool) (h : Storage) (a b : ℕ) :
    (setField h a 4 (flag a on_)).lookup b = if b = a then
      (h.lookup b).map (fun row => Function.update row 4 (flag b on_)) else h.lookup b := by
  by_cases eq : b = a
  · subst b; cases lk : h.lookup a <;> simp [setField,lk]
  · cases lk : h.lookup a <;> simp [setField,lk,eq,Finmap.lookup_insert_of_ne]

private theorem sweep_lookup (on_ : Bool) (h : Storage) (xs : List Cell) (a : ℕ) :
    (sweep on_ h xs).lookup a = if a ∈ xs.map Cell.base then
      (h.lookup a).map (fun row => Function.update row 4 (flag a on_)) else h.lookup a := by
  induction xs generalizing h with
  | nil => simp [sweep]
  | cons c cs ih =>
    change (sweep on_ (setField h c.base 4 (flag c.base on_)) cs).lookup a = _
    rw [ih,lookup_set]
    by_cases e : a = c.base <;> by_cases mem : a ∈ cs.map Cell.base <;>
      simp [e,mem,Function.comp_def,Function.update_idem] at *

private theorem chain_after (on_ : Bool) (h : Storage) (a : ℕ) {ys : List Cell} (c : Chain h 1 ys) :
    Chain (setField h a 4 (flag a on_)) 1 ys := by
  cases lk : h.lookup a with
  | none => simpa [setField,lk] using c
  | some r =>
    rw [setField,lk]
    exact c.edit lk (by decide) (by decide) (.inl (by decide)) _

private theorem chain_sweep (on_ : Bool) (xs : List Cell) {h : Storage} {ys : List Cell}
    (c : Chain h 1 ys) : Chain (sweep on_ h xs) 1 ys := by
  induction xs generalizing h with
  | nil => exact c
  | cons a xs ih => exact ih (chain_after on_ h a.base c)

/-- Caller supplies the left, right and union list heads in registers 0, 6
and 7. Register 1 contains the null sentinel after initialization. -/
def blocks (b : Fin 10) : Block (Fin 10) :=
  let body (src : Fin 10) (next : Fin 10) : Block (Fin 10) :=
    ⟨[.read 0 0 2, .put ⟨2,4,src⟩, .read 0 1 0], .go next⟩
  match b.val with
  | 0 => ⟨[.clear 1], .go 1⟩
  | 1 => ⟨[], .equal 0 1 3 2⟩
  | 2 => body 1 1
  | 3 => ⟨[.copy 6 0], .go 4⟩
  | 4 => ⟨[], .equal 0 1 6 5⟩
  | 5 => body 1 4
  | 6 => ⟨[.copy 7 0], .go 7⟩
  | 7 => ⟨[], .equal 0 1 9 8⟩
  | 8 => body 2 7
  | _ => ⟨[], .stop⟩

abbrev At (i : Fin 10) (m : Memory) := state blocks (entry blocks i) m
private abbrev Run (i j : Fin 10) (m n : Memory) (time : ℕ) :=
  Trace (machine blocks) (At i m) (At j n) time m.heap.keys.card

private theorem scan (test body done_ : Fin 10) (on_ : Bool)
    (testCode : blocks test = ⟨[],.equal 0 1 done_ body⟩)
    (bodyCode : blocks body = ⟨[.read 0 0 2,.put ⟨2,4,if on_ then 2 else 1⟩,.read 0 1 0],.go test⟩)
    (xs : List Cell) (m : Memory) (start : m.regs 0 = head xs) (null : m.regs 1 = .nil)
    (chain : Chain m.heap 1 xs) :
    ∃ n : Memory, Run test done_ m n (5*xs.length+1) ∧ n.heap = sweep on_ m.heap xs ∧
      n.regs 1 = .nil ∧ n.regs 6 = m.regs 6 ∧ n.regs 7 = m.regs 7 := by
  induction xs generalizing m with
  | nil =>
    have jump := block blocks (b:=test) (dst:=done_) (m:=m) (n:=m) (by simp [testCode,runOps])
      (by simp [testCode,Jump.target,start,null,head])
    exact ⟨m,by simpa [testCode] using jump,rfl,null,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨shell,lk,payload,next,⟨base,bk,x,y⟩,tail⟩ := chain
    have cur : m.regs 0 = .ptr c.addr := start
    have jump := block blocks (b:=test) (dst:=body) (m:=m) (n:=m) (by simp [testCode,runOps])
      (by simp [testCode,Jump.target,cur,null])
    have sep : c.addr ≠ c.base := by
      intro eq
      rw [eq,bk] at lk
      obtain rfl := Option.some.inj lk
      rw [x] at payload
      contradiction
    let heap := setField m.heap c.base 4 (flag c.base on_)
    let n : Memory := ⟨Function.update (Function.update m.regs 2 (.ptr c.base)) 0 (head cs),heap⟩
    have edit : runOps m (blocks body).ops = some n := by
      cases on_ <;> simp [bodyCode,runOps,Op.apply,change,cur,lk,payload,null,bk,sep,Finmap.lookup_insert_of_ne,
        next,n,heap,setField,flag,Function.update]
    have work := block blocks (b:=body) (dst:=test) edit (by simp [bodyCode,Jump.target])
    have null' : n.regs 1 = .nil := by simp [n,null]
    obtain ⟨z,rest,out,ended,right,top⟩ := ih n (by simp [n]) null' (chain_after _ _ _ tail)
    have keys : n.heap.keys = m.heap.keys := set_keys ..
    refine ⟨z,?_,out,ended,by simpa [n] using right,by simpa [n] using top⟩
    have all := (jump.then_ work).then_ rest
    simpa [testCode,bodyCode,Op.allocations,keys,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using all

/-- Run the three scans from a shared heap. All intermediate states fit in
the input heap size, and all fields outside the base visibility words survive. -/
theorem join_flags_call (m : Memory) (left right merged : List Cell)
    (leftHead : m.regs 0 = head left) (rightHead : m.regs 6 = head right) (mergedHead : m.regs 7 = head merged)
    (lhs : Chain m.heap 1 left) (rhs : Chain m.heap 1 right) (root : Chain m.heap 1 merged) :
    ∃ n : Memory, ∃ call : (machine blocks).Call (At 0 m) (At 9 n),
      call.time ≤ 5*(left.length+right.length+merged.length)+9 ∧ call.space ≤ m.heap.keys.card ∧
      n.heap.keys = m.heap.keys ∧ ∀ a, n.heap.lookup a =
        if a ∈ merged.map Cell.base then (m.heap.lookup a).map (fun row => Function.update row 4 (.ptr a))
        else if a ∈ (left ++ right).map Cell.base then (m.heap.lookup a).map (fun row => Function.update row 4 .nil)
        else m.heap.lookup a := by
  let initial : Memory := ⟨Function.update m.regs 1 .nil, m.heap⟩
  have start := block blocks (b:=0) (dst:=1) (m:=m) (n:=initial) rfl rfl
  obtain ⟨a,one,ha,na,ra,ma⟩ := scan 1 2 3 false rfl rfl left initial (by simpa [initial] using leftHead)
    (by simp [initial]) lhs
  let second : Memory := ⟨Function.update a.regs 0 (a.regs 6),a.heap⟩
  have j := block blocks (b:=3) (dst:=4) (m:=a) (n:=second) rfl rfl
  obtain ⟨b,two,hb,nb,_,mb⟩ := scan 4 5 6 false rfl rfl right second (by simp [second,ra,initial,rightHead])
    (by simp [second,na]) (ha ▸ chain_sweep false left rhs)
  let third : Memory := ⟨Function.update b.regs 0 (b.regs 7),b.heap⟩
  have k := block blocks (b:=6) (dst:=7) (m:=b) (n:=third) rfl rfl
  have lastChain : Chain third.heap 1 merged := by
    change Chain b.heap 1 merged
    rw [hb]; change Chain (sweep false a.heap right) 1 merged
    rw [ha]; exact chain_sweep _ _ (chain_sweep _ _ root)
  obtain ⟨n,three,hn,_,_,_⟩ := scan 7 8 9 true rfl rfl merged third
    (by simp [third,mb,second,ma,initial,mergedHead]) (by simp [third,nb]) lastChain
  have keysA : a.heap.keys = m.heap.keys := ha ▸ sweep_keys ..
  have keysB : b.heap.keys = m.heap.keys := hb ▸ (sweep_keys ..).trans keysA
  have full := ((((start.then_ one).then_ j).then_ two).then_ k).then_ three
  obtain ⟨call,time,space⟩ := full.call (halt blocks (b:=9) rfl rfl n)
  refine ⟨n,call,?_,?_,hn ▸ (sweep_keys ..).trans keysB,?_⟩
  · change _ ≤ _ at time
    simp [blocks] at time
    omega
  · simpa [blocks,initial,second,third,Op.allocations,keysA,keysB] using space
  · intro addr
    rw [hn,sweep_lookup]
    change (if _ then (b.heap.lookup addr).map _ else b.heap.lookup addr) = _
    rw [hb,sweep_lookup]
    change (if _ then (if _ then (a.heap.lookup addr).map _ else a.heap.lookup addr).map _ else _) = _
    rw [ha,sweep_lookup]
    by_cases l : addr ∈ left.map Cell.base <;> by_cases r : addr ∈ right.map Cell.base <;>
      by_cases z : addr ∈ merged.map Cell.base <;> simp [l,r,z,initial,flag,Function.comp_def,Function.update_idem]

/-- Enter just the positive scan with the replacement packet produced by
a visible deletion. Every listed base acquires the visible flag. -/
def exposePacket : Routine 10 9 := ⟨_,entry blocks 7,instruction blocks⟩

theorem exposePacket_runs (m : Store 10 9) (xs : List Cell) (head_ : m.reg 0=head xs) (null : m.reg 1=.nil)
    (ch : Chain m.heap 1 xs) :
    ∃ n, exposePacket.Runs m n (5*xs.length+1) m.size ∧ n.heap.keys=m.heap.keys ∧ Chain n.heap 1 xs ∧
      ∀ a,n.heap.lookup a=if a∈xs.map Cell.base then (m.heap.lookup a).map (fun r => Function.update r 4 (.ptr a))
        else m.heap.lookup a := by
  obtain ⟨n,run,heap,_,_,_⟩ := scan 7 8 9 true rfl rfl xs ⟨m.reg,m.heap⟩ head_ null ch
  refine ⟨⟨n.regs,n.heap⟩,⟨_,?_,run⟩,heap ▸ sweep_keys ..,heap ▸ chain_sweep true xs ch,?_⟩
  · change instruction blocks (entry blocks 9)=.halt
    exact halt blocks (b:=9) rfl rfl n
  · intro a;rw [heap];exact sweep_lookup true m.heap xs a

/-- A merger list refers to the original caller bases, in upper-chain order. -/
structure HullList (d : Directory) (h : Storage) (S : Finset Point) (xs : List Cell) : Prop where
  chain : Chain h 1 xs
  points : xs.map Cell.point = UpperChain S
  handles : ∀ c ∈ xs, c.base = d.base c.point

private theorem row_visible (p : Point) (a leaf : ℕ) (top : Option ℕ) (live old fresh : Bool) :
    Function.update (baseRow p a leaf top live old) 4 (flag a fresh) = baseRow p a leaf top live fresh := by
  funext j
  fin_cases j <;> rfl

/-- Given the old directory for each operand and the merger's ordered output,
the physical scans establish the base-record invariant for their union. -/
theorem join_directory (m : Memory) (d : Directory) (A B : Finset Point) (live : Point → Bool)
    (repA : d.Rep m.heap A live) (repB : d.Rep m.heap B live) (left right merged : List Cell)
    (lhs : HullList d m.heap A left) (rhs : HullList d m.heap B right) (root : HullList d m.heap (A ∪ B) merged)
    (leftHead : m.regs 0 = head left) (rightHead : m.regs 6 = head right) (mergedHead : m.regs 7 = head merged) :
    ∃ n : Memory, ∃ call : (machine blocks).Call (At 0 m) (At 9 n),
      call.time ≤ 5*(left.length+right.length+merged.length)+9 ∧ call.space ≤ m.heap.keys.card ∧
      n.heap.keys = m.heap.keys ∧ d.Rep n.heap (A ∪ B) live := by
  let S := A ∪ B
  have old (p : Point) (hp : p ∈ S) : ∃ vis : Bool,
      m.heap.lookup (d.base p) = some (baseRow p (d.base p) (d.leaf p) (d.top p) (live p) vis) ∧
      (vis = true → p ∈ vertexFinset A ∨ p ∈ vertexFinset B) := by
    rcases Finset.mem_union.mp hp with ha | hb
    · exact ⟨_,repA _ ha,fun h => .inl (of_decide_eq_true h)⟩
    · exact ⟨_,repB _ hb,fun h => .inr (of_decide_eq_true h)⟩
  have injective {p q : Point} (hp : p ∈ S) (hq : q ∈ S) (addr : d.base p = d.base q) : p = q := by
    obtain ⟨_,lp,_⟩ := old p hp
    obtain ⟨_,lq,_⟩ := old q hq
    rw [addr,lq] at lp
    have eq := Option.some.inj lp
    exact Prod.ext (Word.scalar.inj (congrFun eq 0)).symm (Word.scalar.inj (congrFun eq 1)).symm
  have listed {p} (hp : p ∈ S) {T xs} (sub : T ⊆ S) (list : HullList d m.heap T xs) :
      d.base p ∈ xs.map Cell.base ↔ p ∈ vertexFinset T := by
    constructor
    · intro mem
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
      have seen : c.point ∈ UpperChain T := list.points ▸ List.mem_map_of_mem (f:=Cell.point) hc
      have vertex := mem_upperChain.mp seen
      have same := injective (sub (upperVertices_subset _ vertex)) hp ((list.handles c hc).symm.trans eq)
      exact same ▸ mem_vertexFinset.mpr vertex
    · intro hv
      have seen : p ∈ xs.map Cell.point := list.points ▸ mem_upperChain.mpr (mem_vertexFinset.mp hv)
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp seen
      exact List.mem_map.mpr ⟨c,hc,(list.handles c hc).trans (congrArg d.base eq)⟩
  obtain ⟨n,call,time,space,keys,result⟩ := join_flags_call m left right merged leftHead rightHead mergedHead
    lhs.chain rhs.chain root.chain
  refine ⟨n,call,time,space,keys,?_⟩
  intro p hp
  obtain ⟨vis,before,orig⟩ := old p hp
  simp only [result,List.map_append,List.mem_append,listed hp Finset.Subset.rfl root,
    listed hp Finset.subset_union_left lhs,listed hp Finset.subset_union_right rhs,before]
  dsimp only [S]
  by_cases new_ : p ∈ vertexFinset (A ∪ B)
  · simp only [ite_eq_left new_,decide_eq_true new_,Option.map_some,Option.some.injEq]
    exact row_visible p (d.base p) (d.leaf p) (d.top p) (live p) vis true
  · by_cases seen : p ∈ vertexFinset A ∨ p ∈ vertexFinset B
    · simp only [ite_eq_right new_,ite_eq_left seen,decide_eq_false new_,Option.map_some,Option.some.injEq]
      exact row_visible p (d.base p) (d.leaf p) (d.top p) (live p) vis false
    · cases vis with
      | false => simp only [ite_eq_right new_,ite_eq_right seen,decide_eq_false new_]
      | true => exact False.elim (seen (orig rfl))

end DCH.JoinDelete.Physical.JoinVisibility
