module

public import DCH.Parametric.QueryPageMachine
public import DCH.Merger.Machine.BridgeScript
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! A finite pointer program for the complete vertical search path.
The output stack lists resident node handles from the leaf back to the
root, in the order in which vertical replies are combined. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine

open PointerMachine BTree BTree.Addressed.DirectoryMachine QueryPageMachine
open FingerTree.ReadCode.Block FingerTree.Code.Flow Cslib.Algorithms.Lean
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Mem := PointerMachine.Store (6+2) 4
abbrev base (s : Mem) : PointerMachine.Store 6 4 := s.base (K:=2)

def nodeId : (h : ℕ) → RecordKeys.Tree h → ℕ
  | 0,t => t.1
  | _+1,t => t.1

def path (x : ℝ) : (h : ℕ) → RecordKeys.Tree h → List ℕ
  | 0,t => [t.1]
  | h+1,t => t.1 :: path x h (selected (↑x) t.2.dir).ret.data

theorem path_length (x : ℝ) (h : ℕ) (t : RecordKeys.Tree h) : (path x h t).length = h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [path,ih]

/-- Folding the resident replies in return order recovers the addressed
hierarchy's answer for any binary combiner, including directional ties. -/
theorem descend_path (look : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point)
    (x : ℝ) (h : ℕ) (t : RecordKeys.Tree h) :
    (RecordKeys.descend look merge x h t).ret =
      (path x h t).foldr (fun i a => merge (look i).ret a) none := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have eq := (query_selected (↑x) (RecordKeys.descend look merge x h) t.2.dir).1
    change merge (look t.1).ret (t.2.dir.query _ _).ret = _
    simp only [WithTop.coe_lt_coe] at eq
    rw [eq,ih]
    rfl

private theorem selected_positive {α : Type} (x : ℝ) (p : RecordKeys.Page α) :
    1 ≤ (selected (↑x) p).time := by
  unfold selected
  cases directory p with
  | tip => exact le_rfl
  | fork => exact Nat.le_add_right 1 _

theorem resident_cost (look : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point)
    (x : ℝ) (h : ℕ) (t : RecordKeys.Tree h) :
    ((path x h t).map (fun i => (look i).time)).sum + h + 1 ≤
      (RecordKeys.descend look merge x h t).time := by
  induction h with
  | zero => simp [path,RecordKeys.descend]
  | succ h ih =>
    have eq := (query_selected (↑x) (RecordKeys.descend look merge x h) t.2.dir).2
    simp only [WithTop.coe_lt_coe] at eq
    have sub := ih (selected (↑x) t.2.dir).ret.data
    have := selected_positive x t.2.dir
    simp only [path,List.map_cons,List.sum_cons,RecordKeys.descend]
    omega

def cost (x : ℝ) : (h : ℕ) → RecordKeys.Tree h → ℕ
  | 0,_ => 20
  | h+1,t => 20 + 8 * (selected (↑x) t.2.dir).time + cost x h (selected (↑x) t.2.dir).ret.data

theorem cost_bound (look : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point)
    (x : ℝ) (h : ℕ) (t : RecordKeys.Tree h) :
    cost x h t ≤ 28 * (RecordKeys.descend look merge x h t).time := by
  induction h with
  | zero => change 20 ≤ 28 * ((look t.1).time+2); omega
  | succ h ih =>
    have eq := (query_selected (↑x) (RecordKeys.descend look merge x h) t.2.dir).2
    simp only [WithTop.coe_lt_coe] at eq
    have sub := ih (selected (↑x) t.2.dir).ret.data
    have := selected_positive x t.2.dir
    change 20 + 8 * (selected (↑x) t.2.dir).time + _ ≤ 28 * ((look t.1).time + (t.2.dir.query _ _).time + 1)
    omega

def Kept (a b : Heap 4) := ∀ i row, a.lookup i = some row → b.lookup i = some row

/-- The first field of a resident header points to its child page, or
holds null at a leaf. Other header fields are available to its secondary. -/
def Rep (address : ℕ → ℕ) (heap : Heap 4) : (h : ℕ) → RecordKeys.Tree h → Prop
  | 0,t => ∃ hdr, heap.lookup (address t.1) = some hdr ∧ hdr 0 = .nil
  | h+1,t => ∃ hdr p, heap.lookup (address t.1) = some hdr ∧ hdr 0 = .ptr p ∧
      Stored (fun c => address (nodeId h c.data)) heap (directory t.2.dir) p ∧
      ∀ x : ℝ, Rep address heap h (selected (↑x) t.2.dir).ret.data

def listRow (data tail : Word) : Fin 4 → Word :=
  Function.update (Function.update (fun _ => .nil) 0 data) 1 tail

/-- The stack owns exactly its freshly inserted rows. Popping the stack
therefore reconstructs the heap that was supplied to the collector. -/
inductive OwnedStack (base : Heap 4) : Heap 4 → Word → List ℕ → Prop
  | nil : OwnedStack base base .nil []
  | cons {h w xs} (old : OwnedStack base h w xs) (i : ℕ) :
      OwnedStack base (h.insert (fresh h) (listRow (.ptr i) w)) (.ptr (fresh h)) (i :: xs)

theorem OwnedStack.pop {base h w i xs} (v : OwnedStack base h w (i::xs)) :
    ∃ a tail, w = .ptr a ∧ h.lookup a = some (listRow (.ptr i) tail) ∧
      OwnedStack base (h.erase a) tail xs := by
  cases v with
  | @cons prev tail _ old _ =>
    refine ⟨fresh prev,tail,rfl,Finmap.lookup_insert _,?_⟩
    have free : fresh prev ∉ prev := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) m)
    have undo : ((prev.insert (fresh prev) (listRow (.ptr i) tail)).erase (fresh prev)) = prev := by
      apply Finmap.ext_lookup
      intro j
      by_cases eq : j = fresh prev
      · subst j
        simp [Finmap.lookup_eq_none.mpr free]
      · simp [Finmap.lookup_erase_ne eq,Finmap.lookup_insert_of_ne _ eq]
    rw [undo]
    exact old

def allocate : Routine 8 4 := ⟨2,0,fun i => if i=0 then .alloc 7 1 else .halt⟩
def allocated (s : Mem) : Mem :=
  ⟨Function.update s.reg 7 (.ptr (fresh s.heap)), s.heap.insert (fresh s.heap) (fun _ => .nil)⟩

private theorem freshCard (h : Heap 4) (r : Fin 4 → Word) :
    (h.insert (fresh h) r).keys.card = h.keys.card + 1 := by
  have keys : (h.insert (fresh h) r).keys = insert (fresh h) h.keys := by ext i; simp [Finmap.mem_keys]
  have free : fresh h ∉ h.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) m)
  rw [keys, Finset.card_insert_of_notMem free]

private theorem alloc_runs (s : Mem) : allocate.Runs s (allocated s) 1 (s.size+1) := by
  have st : allocate.machine.step (allocate.state allocate.first s) =
      some (allocate.state (1 : Fin 2) (allocated s)) := rfl
  exact ⟨(1 : Fin 2),rfl,(Trace.step st (Trace.refl _)).weaken le_rfl
    (by simp [Routine.state, allocated, PointerMachine.Store.size, freshCard])⟩

def save : Script 8 4 := ops [.write 7 0 0, .write 7 1 6,
  .assignment (.copy 7 6), .assignment (.copy 0 7), .read 0 0 0]

def push := Routine.seq 0 allocate (save.code 0)

def pushedHeap (s : Mem) : Heap 4 := s.heap.insert (fresh s.heap) (listRow (s.reg 0) (s.reg 6))
def pushed (s : Mem) (w : Word) : Mem :=
  ⟨Function.update (Function.update (Function.update s.reg 6 (.ptr (fresh s.heap))) 7 (s.reg 0)) 0 w,
    pushedHeap s⟩

private theorem push_kept (s : Mem) : Kept s.heap (pushedHeap s) := by
  intro i v rd
  have ne : i ≠ fresh s.heap := fun eq => Nat.not_succ_le_self _
    (Finset.le_sup (f:=Nat.succ) (eq ▸ Finmap.mem_of_lookup_eq_some rd : fresh s.heap ∈ s.heap.keys))
  exact (Finmap.lookup_insert_of_ne _ ne).trans rd

private theorem push_runs (s : Mem) {i hdr} (ptr : s.reg 0 = .ptr i) (valid : s.heap.lookup i = some hdr) :
    push.Runs s (pushed s (hdr 0)) 12 (s.size+1) := by
  have free : fresh s.heap ≠ i := by
    intro eq
    exact Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) (eq ▸ Finmap.mem_of_lookup_eq_some valid :
      fresh s.heap ∈ s.heap.keys))
  have run : save.exec (allocated s) = some (pushed s (hdr 0)) := by
    simp [save,ops,Script.exec,Atom.exec,allocated,pushed,pushedHeap,listRow,Assignment.eval,
      PointerMachine.Store.put,Function.update,ptr,Finmap.lookup_insert_of_ne _ free.symm,valid]
    ext j
    fin_cases j <;> simp
  have go := Routine.seq_runs 0 (alloc_runs s) (save.sound 0 run).1
  exact go.mono (by decide) (by simp [allocated,PointerMachine.Store.size,freshCard])

def resume : Routine 8 4 := .seq 0 (program.bank 2) ((Assignment.clear 7).routine 4)
def body : Routine 8 4 := .seq 0 push (.branch (.equal 0 3) (.skip 8 4) resume)
def collect : Routine 8 4 := .repeatWhile (.equal 7 3) 0 body


private theorem after_leaf (s : Mem) {i hdr} (ptr : s.reg 0 = .ptr i) (rd : s.heap.lookup i = some hdr)
    (leaf : hdr 0 = .nil) (zero : s.reg 3 = .nil) :
    body.Runs s (pushed s .nil) 14 (s.size+1) := by
  let z := pushed s .nil
  have size : z.size = s.size+1 := freshCard _ _
  have test : (Comparison.equal 0 3).target z = some true := by
    simp [Comparison.target,z,pushed,zero]
  have yes := Routine.branch_runs (P:=Routine.skip 8 4) (Q:=resume) test (Routine.skip_runs z)
  have go := Routine.seq_runs 0 (leaf ▸ push_runs s ptr rd) yes
  exact go.mono (by decide) (by rw [size];omega)

private theorem after_node (s : Mem) {i hdr} (ptr : s.reg 0 = .ptr i) (rd : s.heap.lookup i = some hdr)
    {pg : ℕ} (node : hdr 0 = .ptr pg) (q : Ratio) (args : Probe (some q) (base s).reg)
    {α : Type} {d : Directory α} {id : Child α → ℕ} (rep : Stored id s.heap d pg) :
    ∃ u, body.Runs s u (16 + 8 * (selectChild (↑q.value) d).time) (s.size+1) ∧
      u.heap = pushedHeap s ∧ u.reg 0 = .ptr (id (selectChild (↑q.value) d).ret) ∧
      u.reg 6 = .ptr (fresh s.heap) ∧ u.reg 7 = .nil ∧ Probe (some q) (base u).reg := by
  let z := pushed s (.ptr pg)
  have size : z.size = s.size+1 := freshCard _ _
  have probe : Probe (some q) (base z).reg := by
    obtain ⟨zero,num,den⟩ := args
    exact ⟨(by simpa [z,pushed,base,PointerMachine.Store.base] using zero),
      (by simpa [z,pushed,base,PointerMachine.Store.base] using num),
      (by simpa [z,pushed,base,PointerMachine.Store.base] using den)⟩
  have cur : (base z).reg 0 = .ptr pg := by simp [z,pushed,base,PointerMachine.Store.base]
  obtain ⟨t,run,heap,out,valid⟩ := lookup_runs (s:=base z) (rep.mono (push_kept s)) (some q) cur probe
  change program.Runs _ _ (8 * (selectChild (↑q.value) d).time) _ at run
  change t.reg 0 = .ptr (id (selectChild (↑q.value) d).ret) at out
  let m := t.extend (z.extra (R:=6) (K:=2))
  have walk := program.bank_runs (z.extra (R:=6) (K:=2)) run
  rw [PointerMachine.Store.extend_base] at walk
  let u := m.put 7 .nil
  have clear : (Assignment.clear 7 : Assignment 8).eval m = some u := rfl
  have finish := Routine.seq_runs 0 walk (Assignment.runs clear)
  have baseSize : (base z).size = z.size := rfl
  have sizeM : m.size = z.size := congrArg Finset.card (congrArg Finmap.keys heap)
  have neg : (Comparison.equal 0 3).target z = some false := by
    have zero : z.reg 3 = .nil := probe.1
    simp [Comparison.target,z,pushed,show s.reg 3 = .nil from args.1]
  have sel := Routine.branch_runs (P:=Routine.skip 8 4) (Q:=resume) neg finish
  have go := Routine.seq_runs 0 (node ▸ push_runs s ptr rd) sel
  have same (j : Fin 6) : (base u).reg j = t.reg j := by
    have ne : Fin.castAdd 2 j ≠ 7 := by intro eq; have := congrArg Fin.val eq; simp at this; omega
    simp [base,u,m,PointerMachine.Store.base,PointerMachine.Store.put,Function.update_of_ne ne,
        PointerMachine.Store.extend]
  have keptHead : u.reg 6 = z.reg 6 := by
    change Function.update m.reg 7 Word.nil (Fin.natAdd 6 (0 : Fin 2)) = _
    rw [Function.update_of_ne (by decide : Fin.natAdd 6 (0 : Fin 2) ≠ 7)]
    change Fin.addCases (motive:=fun _ => Word) t.reg (z.extra (R:=6) (K:=2)) (Fin.natAdd 6 (0 : Fin 2)) = _
    rw [Fin.addCases_right]
    rfl
  refine ⟨u,go.mono (by omega) ?_,heap,?_,?_,?_,?_⟩
  · change max (s.size+1) (max z.size (max (base z).size m.size)) ≤ _
    rw [baseSize,sizeM,size];omega
  · exact (same 0).trans out
  · exact keptHead.trans (by simp [z,pushed])
  · simp [u,PointerMachine.Store.put]
  · exact ⟨(same 3).trans valid.1, (same 1).trans valid.2.1, (same 2).trans valid.2.2⟩

private theorem collect_aux (address : ℕ → ℕ) (original : Heap 4) (q : Ratio) (h : ℕ)
    (t : RecordKeys.Tree h) (rep : Rep address original h t) (s : Mem) (kept : Kept original s.heap)
    (ptr : s.reg 0 = .ptr (address (nodeId h t))) (args : Probe (some q) (base s).reg)
    (running : s.reg 7 = .nil) {suffix : List ℕ} (stack : OwnedStack original s.heap (s.reg 6) suffix) :
    ∃ u, collect.Runs s u (cost q.value h t) (s.size+h+1) ∧ u.size = s.size+h+1 ∧
      OwnedStack original u.heap (u.reg 6) (((path q.value h t).map address).reverse ++ suffix) ∧
      u.reg 3 = .nil := by
  induction h generalizing s suffix with
  | zero =>
    have zero : s.reg 3 = .nil := args.1
    have go : (Comparison.equal 7 3).target s = some true := by simp [Comparison.target,running,zero]
    have own : OwnedStack original (pushedHeap s) (.ptr (fresh s.heap)) (address t.1::suffix) := by
      simpa [pushedHeap,ptr,nodeId] using stack.cons (address t.1)
    obtain ⟨hdr,rd,end_⟩ := rep
    let u := pushed s .nil
    have head := after_leaf s ptr (kept _ _ rd) end_ zero
    have stop : (Comparison.equal 7 3).target u = some false := by
      simp [Comparison.target,u,pushed,ptr,zero]
    have last : collect.Runs u u 1 u.size := Routine.while_done stop
    have run := Routine.while_step go head last
    have size : u.size = s.size+1 := freshCard _ _
    refine ⟨u,run.mono (by change 17 ≤ 20; decide) (by rw [size];omega),by simpa using size,?_,?_⟩
    · simpa [path,u,pushed] using own
    · simp [u,pushed,zero]
  | succ h ih =>
    have zero : s.reg 3 = .nil := args.1
    have go : (Comparison.equal 7 3).target s = some true := by simp [Comparison.target,running,zero]
    have own : OwnedStack original (pushedHeap s) (.ptr (fresh s.heap)) (address t.1::suffix) := by
      simpa [pushedHeap,ptr,nodeId] using stack.cons (address t.1)
    obtain ⟨hdr,pg,rd,down,page,children⟩ := rep
    obtain ⟨u,step,heap,cursor,head,next,probe⟩ := after_node s ptr (kept _ _ rd) down q args (page.mono kept)
    let c := (selected (↑q.value) t.2.dir).ret.data
    have preserved : Kept original u.heap := by
      rw [heap]
      exact fun i v hv => push_kept s i v (kept _ _ hv)
    have size : u.size = s.size+1 := by change u.heap.keys.card = _;rw [heap];exact freshCard _ _
    have owned : OwnedStack original u.heap (u.reg 6) (address t.1::suffix) := by rw [heap,head];exact own
    obtain ⟨v,tail,sz,stack',null⟩ := ih c (children q.value) u preserved cursor probe next owned
    have run := Routine.while_step go step tail
    refine ⟨v,run.mono ?_ (by rw [size];omega),by omega,?_,null⟩
    · change 16 + 8 * (selected (↑q.value) t.2.dir).time + 2 + cost q.value h c ≤
        20 + 8 * (selected (↑q.value) t.2.dir).time + cost q.value h c
      omega
    · simpa [path,c,List.append_assoc] using stack'

/-- One temporary row per visited resident node. Releasing the returned
owned stack restores the supplied heap, including all resident headers. -/
theorem collect_ratio_runs (address : ℕ → ℕ) (q : Ratio) (h : ℕ) (t : RecordKeys.Tree h)
    (s : Mem) (rep : Rep address s.heap h t) (ptr : s.reg 0 = .ptr (address (nodeId h t)))
    (args : Probe (some q) (base s).reg) (empty : s.reg 6 = .nil) (running : s.reg 7 = .nil) :
    ∃ u, collect.Runs s u (cost q.value h t) (s.size+h+1) ∧ u.size = s.size+h+1 ∧
      OwnedStack s.heap u.heap (u.reg 6) (((path q.value h t).map address).reverse) ∧ u.reg 3 = .nil := by
  have init : OwnedStack s.heap s.heap (s.reg 6) [] := empty ▸ .nil
  simpa using collect_aux address s.heap q h t rep s (fun _ _ hv => hv) ptr args running init

theorem collect_runs (address : ℕ → ℕ) (x : ℝ) (h : ℕ) (t : RecordKeys.Tree h)
    (s : Mem) (rep : Rep address s.heap h t) (ptr : s.reg 0 = .ptr (address (nodeId h t)))
    (args : Probe (some (.scalar x)) (base s).reg) (empty : s.reg 6 = .nil) (running : s.reg 7 = .nil) :
    ∃ u, collect.Runs s u (cost x h t) (s.size+h+1) ∧ u.size = s.size+h+1 ∧
      OwnedStack s.heap u.heap (u.reg 6) (((path x h t).map address).reverse) ∧ u.reg 3 = .nil := by
  simpa [Ratio.scalar,Ratio.value] using collect_ratio_runs address (.scalar x) h t s rep ptr args empty running

def rootProgram : Routine 8 4 := .branch (.equal 0 3) (.skip 8 4) collect

def rootPath (x : ℝ) : RecordKeys.Root → List ℕ
  | .empty => []
  | .live h t => path x h t

def RootRep (address : ℕ → ℕ) (s : Mem) : RecordKeys.Root → Prop
  | .empty => s.reg 0 = .nil
  | .live h t => s.reg 0 = .ptr (address (nodeId h t)) ∧ Rep address s.heap h t

theorem root_runs (address : ℕ → ℕ) (q : Ratio) (rt : RecordKeys.Root) (s : Mem)
    (rep : RootRep address s rt) (args : Probe (some q) (base s).reg)
    (empty : s.reg 6 = .nil) (running : s.reg 7 = .nil)
    (look : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point) :
    let ns := rootPath q.value rt
    ∃ u, rootProgram.Runs s u (1 + 28 * (rt.descend look merge q.value).time) (s.size+ns.length) ∧
      u.size = s.size + ns.length ∧ OwnedStack s.heap u.heap (u.reg 6) ((ns.map address).reverse) ∧
      u.reg 3 = .nil := by
  have zero : s.reg 3 = .nil := args.1
  cases rt with
  | empty =>
    have branch : (Comparison.equal 0 3).target s = some true := by
      simp [Comparison.target,show s.reg 0 = .nil from rep,zero]
    have run := Routine.branch_runs (P:=Routine.skip 8 4) (Q:=collect) branch (Routine.skip_runs s)
    exact ⟨s,run.mono (by change 1 ≤ 29; decide) (by simp [rootPath]),by simp [rootPath],
      empty ▸ OwnedStack.nil,zero⟩
  | live h t =>
    obtain ⟨ptr,stored⟩ := rep
    obtain ⟨u,run,size,stack,clear⟩ := collect_ratio_runs address q h t s stored ptr args empty running
    have branch : (Comparison.equal 0 3).target s = some false := by simp [Comparison.target,ptr,zero]
    have call := Routine.branch_runs (P:=Routine.skip 8 4) (Q:=collect) branch run
    have time := cost_bound look merge q.value h t
    exact ⟨u,call.mono (by change _ ≤ 1+28*(RecordKeys.descend look merge q.value h t).time;omega)
      (by simp [rootPath,path_length]),by simpa [rootPath,path_length,Nat.add_assoc] using size,stack,clear⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine
