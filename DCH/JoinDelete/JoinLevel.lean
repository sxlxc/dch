module

public import DCH.JoinDelete.ExtractorSources
import Mathlib.Tactic

/-! Install the newly returned union level above the two input roots of Join.
The scan fills the predecessor thread and counts occurrences. One new forest
header records the merger directory, both child addresses, and both extrema. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinLevel
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def one : Fragment := .straight [.put ⟨2,8,4⟩,.copy 2 4,.read 2 1 2,.arithmetic .add 5 6 5]
def walk := one.repeatUntil 2 3
def back : Routine 10 9 := ⟨walk.length,walk.first,walk.code⟩
def init : Code := ops [.assignment (.copy 0 2),.assignment (.clear 3),.assignment (.clear 4),
  .assignment (.constant 0 5),.assignment (.constant 1 6)]

private theorem walk_runs (xs : List ℕ) (m : Memory) (prev : Word) (count : ℕ)
    (unique : xs.Nodup) (forward : Links m.heap 1 xs .nil) (cur : m.regs 2=nextAt xs .nil)
    (nil_ : m.regs 3=.nil) (last : m.regs 4=prev) (n_ : m.regs 5=.scalar count) (unit : m.regs 6=.scalar 1) :
    ∃ n,walk.Runs m n (7*xs.length+1) m.heap.keys.card ∧ Preserves m.heap n.heap 8 ∧
      Links n.heap 8 xs.reverse prev ∧ n.regs 4=nextAt xs.reverse prev ∧ n.regs 5=.scalar (count+xs.length : ℕ) ∧
      (∀ i∉xs,n.heap.lookup i=m.heap.lookup i) ∧ (∀ j : Fin 10,j≠2 → j≠4 → j≠5 → n.regs j=m.regs j) := by
  induction xs generalizing m prev count with
  | nil =>
    exact ⟨m,(Fragment.empty _ _ _ m (cur.trans nil_.symm)).weaken (by simp) le_rfl,.refl ..,trivial,last,
      by simpa using n_,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨row,lk,ptr_⟩ := fetch forward.1
    change m.regs 2=.ptr a at cur
    let h := m.heap.insert a (Function.update row 8 prev)
    let k : Memory := ⟨Function.update (Function.update (Function.update m.regs 4 (.ptr a)) 2 (nextAt xs .nil)) 5
      (.scalar (count+1 : ℕ)),h⟩
    have tick : runOps m [.put ⟨2,8,4⟩,.copy 2 4,.read 2 1 2,.arithmetic .add 5 6 5]=some k := by
      simp [runOps,Op.apply,change,cur,last,lk,n_,unit,ptr_,h,k,Arithmetic.eval,Function.update]
    have step : one.Runs m k 5 m.heap.keys.card := by simpa [one,Op.allocations] using Fragment.straight_run tick
    have frame : Preserves m.heap k.heap 8 := .edit lk ..
    obtain ⟨n,rest,fr,links,top,num,away,regs⟩ := ih k (.ptr a) (count+1) (List.nodup_cons.mp unique).2
      (forward.2.copy fun i _ => frame.2 i 1 (by decide)) (by simp [k,Function.update]) nil_
      (by simp [k,Function.update]) (by simp [k]) unit
    have key : n.heap.lookup a=some (Function.update row 8 prev) := (away a (List.nodup_cons.mp unique).1).trans (Finmap.lookup_insert ..)
    refine ⟨n,(Fragment.again one 2 3 (by simp [cur,nil_]) step rest).weaken (by simp;omega) (by simp [frame.1]),
      frame.trans fr,?_,?_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using num,?_,?_⟩
    · rw [List.reverse_cons,links_append]
      exact ⟨links,by simp [FingerTree.Code.read,key,nextAt],trivial⟩
    · simpa [List.reverse_cons,nextAt_append,nextAt] using top
    · intro i no
      exact (away i (fun hi => no (.tail _ hi))).trans (Finmap.lookup_insert_of_ne _ (fun eq => no (eq ▸ List.mem_cons_self)))
    · intro j n2 n4 n5
      exact (regs j n2 n4 n5).trans (by simp [k,Function.update_of_ne,n2,n4,n5])

def alloc : Routine 16 9 := ⟨2,0,fun i => if i=0 then .alloc 13 1 else .halt⟩
def rootOf (h : Storage) := h.keys.sup Nat.succ
def blank : Fin 9→Word := fun _ => .nil
def allocated (m : Mem) : Mem := ⟨Function.update m.reg 13 (.ptr (rootOf m.heap)),m.heap.insert (rootOf m.heap) blank⟩

theorem alloc_runs (m : Mem) : alloc.Runs m (allocated m) 1 (m.size+1) := by
  have free : rootOf m.heap∉m.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have step : alloc.machine.step (alloc.state alloc.first m)=some (alloc.state (1 : Fin 2) (allocated m)) := rfl
  refine ⟨(1 : Fin 2),rfl,(Trace.step step (Trace.refl _)).weaken le_rfl ?_⟩
  simp [Routine.state,allocated,Store.size,insertKeys,Finset.card_insert_of_notMem free]

def fields : Code := ops [.write 13 0 9,.write 13 1 0,.write 13 8 4,.write 13 2 5,.write 13 3 12,.write 13 4 15]
def program : Routine 16 9 := .seq 0 (init.code 0) (.seq 0 (back.bank 6) (.seq 0 alloc (fields.code 0)))
def header (dir left right : ℕ) (xs : List Cell) := Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update blank 0 (.ptr dir)) 1 (head xs))
    8 (ptr (lastAddr xs))) 2 (.scalar xs.length)) 3 (.ptr left)) 4 (.ptr right)

structure Root (h : Storage) (node dir left right : ℕ) (xs : List Cell) : Prop where
  data : h.lookup node=some (header dir left right xs)
  level : Thread h node xs

/-- The published merger locator in field three of each output shell
survives threading. All pre-existing rows outside the output are untouched. -/
theorem program_runs (m : Mem) (xs : List Cell) (dir left right : ℕ)
    (chain : Chain m.heap 1 xs) (start : m.reg 0=head xs) (cache : m.reg 9=.ptr dir)
    (lhs : m.reg 12=.ptr left) (rhs : m.reg 15=.ptr right) :
    ∃ n node,program.Runs m n (7*xs.length+27) (m.size+1) ∧ Root n.heap node dir left right xs ∧
      node∉m.heap.keys ∧ n.heap.keys=insert node m.heap.keys ∧
      (∀ i,i≠node → i∉xs.map Cell.addr → n.heap.lookup i=m.heap.lookup i) ∧
      (∀ i f,i≠node → f≠8 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      n.reg 13=.ptr node ∧ n.reg 0=head xs ∧ n.reg 9=.ptr dir ∧ n.reg 12=.ptr left ∧ n.reg 15=.ptr right := by
  let u := ((((m.put 2 (head xs)).put 3 .nil).put 4 .nil).put 5 (.scalar 0)).put 6 (.scalar 1)
  have setup : init.exec m=some u := by simp [init,ops,Script.exec,Atom.exec,Assignment.eval,start,u]
  let raw : Memory := ⟨(Store.base (K:=6) u).reg,u.heap⟩
  have hd : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  obtain ⟨k,scan,frame,backward,tail,amount,away,ks⟩ := walk_runs (xs.map Cell.addr) raw .nil 0 chain.nodup
    (chain_fields chain) (by change u.reg 2=_;simp [u,Store.put,Function.update,hd]) rfl rfl (by change Word.scalar 0=Word.scalar (0:ℕ);simp) rfl
  let local_ : ExtractorMove.Local := ⟨k.regs,k.heap⟩
  let v := local_.extend (Store.extra (R:=10) (K:=6) u)
  have core : back.Runs (Store.base (K:=6) u) local_ (7*xs.length+1) u.size := ⟨walk.last,walk.halt,by change walk.Runs raw k (7*xs.length+1) raw.heap.keys.card;rw [List.length_map] at scan;exact scan⟩
  have bank := back.bank_runs (Store.extra (R:=10) (K:=6) u) core
  rw [Store.extend_base] at bank
  have size : v.size=m.size := congrArg Finset.card frame.1.symm
  let node := rootOf v.heap
  have new_ : node∉v.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have fresh : node∉m.heap.keys := frame.1 ▸ new_
  have apart : node∉xs.map Cell.addr := fun hi => fresh (chain.live _ hi)
  have first : v.reg 0=head xs := (ks 0 (by decide) (by decide) (by decide)).trans start
  have dreg : v.reg 9=.ptr dir := (ks 9 (by decide) (by decide) (by decide)).trans cache
  have last : v.reg 4=ptr (lastAddr xs) := tail.trans (reverseLast xs)
  have num : v.reg 5=.scalar xs.length := by change k.regs 5=_;simpa using amount
  let w := allocated v
  let n : Mem := ⟨w.reg,v.heap.insert node (header dir left right xs)⟩
  have initRoot : fields.exec w=some n := by
    simp [fields,ops,Script.exec,Atom.exec,w,allocated,node,n,first,dreg,last,num,
      show v.reg 12=.ptr left from lhs,show v.reg 15=.ptr right from rhs,Finmap.insert_insert,header,Function.update]
  have raised : Extends v.heap n.heap := fun i row lk => (Finmap.lookup_insert_of_ne _ (fun (eq : i=node) => new_ (eq ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk
  have row : n.heap.lookup node=some (header dir left right xs) := Finmap.lookup_insert ..
  have prior : Chain v.heap 1 xs := frame.chain (by decide) (by decide) (by decide) chain
  have th : Thread n.heap node xs := ⟨⟨by simp [hd,FingerTree.Code.read,row,header,Function.update],chain_fields (raised.chain prior)⟩,
    ⟨by simp [reverseLast,FingerTree.Code.read,row,header,Function.update],backward.copy fun i hi =>
      by unfold FingerTree.Code.read;rw [show n.heap.lookup i=v.heap.lookup i from Finmap.lookup_insert_of_ne _ (fun eq => apart (eq ▸ List.mem_reverse.mp hi))];rfl⟩,
    List.nodup_cons.mpr ⟨apart,chain.nodup⟩,raised.chain prior⟩
  refine ⟨n,node,(Routine.seq_runs 0 (init.sound 0 setup).1 (Routine.seq_runs 0 bank (Routine.seq_runs 0 (alloc_runs v) (fields.sound 0 initRoot).1))).mono
    ?_ ?_,⟨row,th⟩,fresh,(insertKeys ..).trans (congrArg (insert node) frame.1.symm),?_,?_,rfl,first,dreg,lhs,rhs⟩
  · change 10+1+(7*xs.length+1+1+(1+1+12))≤_;omega
  · have wsize : w.size=v.size+1 := by change (v.heap.insert node blank).keys.card=v.heap.keys.card+1;rw [insertKeys,Finset.card_insert_of_notMem new_]
    change max m.size (max m.size (max (v.size+1) w.size))≤m.size+1;omega
  · intro i ne no
    exact (Finmap.lookup_insert_of_ne _ ne).trans (away i no)
  · intro i f ne nf
    exact (show FingerTree.Code.read n.heap i f=FingerTree.Code.read v.heap i f by
      simp [FingerTree.Code.read,n,Finmap.lookup_insert_of_ne,ne]).trans (frame.2 i f nf)

end DCH.JoinDelete.Physical.JoinLevel
