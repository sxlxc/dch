module

public import DCH.Merger.Machine.StaticCreate
public import DCH.Merger.Machine.BridgeTable
import Mathlib.Tactic

/-! Build the source predecessors and source membership flags on the
same shell cells that the creation program returns as locators. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceRows
open PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def blocks (d : Bool) (b : Fin 3) : Block (Fin 3) :=
  match b.val with
  | 0 => ⟨[],.equal 0 2 2 1⟩
  | 1 => ⟨[.put ⟨0,8,1⟩,.put ⟨0,3,if d then 2 else 0⟩,.put ⟨0,4,if d then 0 else 2⟩,
      .copy 0 1,.read 0 1 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (d : Bool) (b : Fin 3) (m : Memory) := state (blocks d) (entry (blocks d) b) m
abbrev Run (d : Bool) (m n : Memory) (k : ℕ) := Trace (machine (blocks d)) (At d 0 m) (At d 2 n) k m.heap.keys.card

def patched (d : Bool) (q : Cell) (prev : Word) (r : Fin 9 → Word) :=
  Function.update (Function.update (Function.update r 8 prev) 3 (BridgeTable.flag q.addr (!d))) 4 (BridgeTable.flag q.addr d)

def Marked (h : Storage) (d : Bool) (q : Cell) (prev : Word) :=
  FingerTree.Code.read h q.addr 8=some prev ∧ FingerTree.Code.read h q.addr 3=some (BridgeTable.flag q.addr (!d)) ∧
  FingerTree.Code.read h q.addr 4=some (BridgeTable.flag q.addr d)

def Rows (h : Storage) (d : Bool) (prev : Word) : List Cell → Prop
  | [] => True
  | q::qs => Marked h d q prev ∧ Rows h d (.ptr q.addr) qs

structure Frame (h k : Storage) (xs : List Cell) : Prop where
  keys : k.keys=h.keys
  field : ∀ i f, (i ∉ xs.map Cell.addr ∨ (f ≠ 3 ∧ f ≠ 4 ∧ f ≠ 8)) →
    FingerTree.Code.read k i f=FingerTree.Code.read h i f

theorem Frame.chain {h k xs} (keep : Frame h k xs) {ys f}
    (safe : f ≠ 3 ∧ f ≠ 4 ∧ f ≠ 8) (chain : Chain h f ys) : Chain k f ys := by
  induction ys with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨row,lk,base,next,⟨r,rd,rx,ry⟩,tail⟩ := chain
    have get (i : ℕ) (j : Fin 9) (good : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 8) (rec : Fin 9 → Word) (live : h.lookup i=some rec) :
        FingerTree.Code.read k i j=some (rec j) := by rw [keep.field _ _ (.inr good)]; simp [FingerTree.Code.read,live]
    obtain ⟨row',lk',eq⟩ := fetch (get _ 0 (by decide) _ lk)
    obtain ⟨r',rd',ex⟩ := fetch (get _ 0 (by decide) _ rd)
    refine ⟨row',lk',eq.trans base,?_,⟨r',rd',ex.trans rx,?_⟩,ih tail⟩
    · simpa [FingerTree.Code.read,lk',next] using get _ f safe _ lk
    · simpa [FingerTree.Code.read,rd',ry] using get _ 1 (by decide) _ rd

theorem singleFrame {h : Storage} {q : Cell} (d : Bool) (prev : Word) {row : Fin 9 → Word} (lk : h.lookup q.addr=some row) :
    Frame h (h.insert q.addr (patched d q prev row)) [q] := by
  refine ⟨by rw [insertKeys,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)],?_⟩
  intro i f ok
  by_cases eq : i=q.addr
  · subst i
    obtain ⟨n3,n4,n8⟩ := ok.resolve_left (by simp)
    simp [FingerTree.Code.read,patched,Function.update,n3,n4,n8,lk]
  · simp [FingerTree.Code.read,Finmap.lookup_insert_of_ne,eq]

theorem Frame.rows {h k xs d xs'} (f : Frame h k xs') (apart : (xs.map Cell.addr).Disjoint (xs'.map Cell.addr))
    (prev : Word) (old : Rows h d prev xs) : Rows k d prev xs := by
  induction xs generalizing prev with
  | nil => trivial
  | cons q qs ih =>
    have no : q.addr ∉ xs'.map Cell.addr := fun mem => apart (by simp) mem
    refine ⟨?_,ih (fun a h' => apart (.tail _ h') ) _ old.2⟩
    obtain ⟨a,b,c⟩ := old.1
    exact ⟨(f.field _ _ (.inl no)).trans a,(f.field _ _ (.inl no)).trans b,(f.field _ _ (.inl no)).trans c⟩

def lastFrom (prior : Word) : List Cell → Word
  | [] => prior
  | q::qs => lastFrom (.ptr q.addr) qs

theorem walk_state (d : Bool) (xs : List Cell) (prev : Word) (m : Memory) (chain : Chain m.heap 1 xs)
    (cur : m.regs 0=head xs) (pre : m.regs 1=prev) (null : m.regs 2=.nil) :
    ∃ n, Run d m n (7*xs.length+1) ∧ Frame m.heap n.heap xs ∧ Rows n.heap d prev xs ∧
      n.regs 0=.nil ∧ n.regs 1=lastFrom prev xs ∧ ∀ i : Fin 10, 2 ≤ i.val → n.regs i=m.regs i := by
  induction xs generalizing prev m with
  | nil =>
    have step := block (blocks d) (b:=0) (dst:=2) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    exact ⟨m,by simpa [blocks] using step,⟨rfl,fun _ _ _ => rfl⟩,trivial,cur,pre,fun _ _ => rfl⟩
  | cons q qs ih =>
    have no := (List.nodup_cons.mp chain.nodup).1
    obtain ⟨row,lk,_,next,_,tail⟩ := chain
    let heap := m.heap.insert q.addr (patched d q prev row)
    let t : Memory := ⟨Function.update (Function.update m.regs 1 (.ptr q.addr)) 0 (head qs),heap⟩
    have once := singleFrame d prev lk
    have take := block (blocks d) (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,cur,head,null])
    have write := block (blocks d) (b:=1) (dst:=0) (m:=m) (n:=t)
      (by cases d <;> simp [blocks,runOps,Op.apply,change,t,heap,patched,BridgeTable.flag,cur,head,lk,pre,
        Function.update,next,null]) rfl
    have step : Trace (machine (blocks d)) (At d 0 m) (At d 0 t) 7 m.heap.keys.card := by
      simpa [blocks,Op.allocations] using take.then_ write
    obtain ⟨z,finish,frame,rest,empty,last,keep⟩ := ih (.ptr q.addr) t (once.chain (by decide) tail)
      (by simp [t]) (by simp [t,Function.update]) (by simp [t,Function.update,null])
    have init : Marked t.heap d q prev := by simp [Marked,t,heap,patched,FingerTree.Code.read,Function.update]
    refine ⟨z,?_,⟨frame.keys.trans once.keys,?_⟩,
      ⟨⟨(frame.field _ _ (.inl no)).trans init.1,(frame.field _ _ (.inl no)).trans init.2.1,
        (frame.field _ _ (.inl no)).trans init.2.2⟩,rest⟩,empty,last,?_⟩
    · have s := step.then_ finish
      have keys : t.heap.keys=m.heap.keys := once.keys
      simpa [keys,Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using s
    · intro i j safe
      rw [frame.field i j (safe.imp_left (fun no mem => no (.tail _ mem)))]
      apply once.field
      exact safe.imp_left (fun no mem => no (by
        have eq : i=q.addr := by simpa using mem
        simp [eq]))
    · intro i hi
      rw [keep i hi]
      simp [t,Function.update,show i≠0 by omega,show i≠1 by omega]

theorem walk (d : Bool) (xs : List Cell) (prev : Word) (m : Memory) (chain : Chain m.heap 1 xs)
    (cur : m.regs 0=head xs) (pre : m.regs 1=prev) (null : m.regs 2=.nil) :
    ∃ n, Run d m n (7*xs.length+1) ∧ Frame m.heap n.heap xs ∧ Rows n.heap d prev xs := by
  obtain ⟨n,h,f,rows,_⟩ := walk_state d xs prev m chain cur pre null
  exact ⟨n,h,f,rows⟩


end DCH.Merger.Physical.SourceRows
