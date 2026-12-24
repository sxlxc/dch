module

public import DCH.Merger.Machine.DiscoveryRun
import Mathlib.Tactic

/-! On a merger of disjoint inputs, every genuinely new occurrence is
registered directly from the public packet. No opposite-chain traversal
is performed. The input shell's unused fields come from the actual
public allocator; no extra oracle is supplied to the program. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Discovery
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment Register Creation
open scoped Classical

def disjointProgram (d : Bool) := (Fragment.straight (saveOps d)).seq ((Register.packet d).seq restore)

theorem packet_absent {I : Inputs} {d : Bool} {p : Point} {xs : List Cell} (legal : I.Legal)
    (edit : LegalReplace I d p (xs.map Cell.point)) (gone : p∉xs.map Cell.point)
    (dis : Disjoint (I.replace d p (xs.map Cell.point)).left.toFinset (I.replace d p (xs.map Cell.point)).right.toFinset) :
    ∀ q∈xs, q.point∉I.side (!d) := by
  obtain ⟨v,_,_,eq,_,fresh⟩ := edit.splice_view legal gone
  intro q hq oth
  have inSide : q.point∈(I.replace d p (xs.map Cell.point)).side d := by
    rw [←eq];simp only [SpliceView.newList,fresh,List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hq)))
  cases d with
  | false => exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr inSide) (List.mem_toFinset.mpr oth)
  | true => exact Finset.disjoint_left.mp dis (List.mem_toFinset.mpr oth) (List.mem_toFinset.mpr inSide)

theorem absent_frame {b m : Memory} {I dir l r A B es} (st : Ready b I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (ex : Extends b.heap m.heap) (new_ : ∀ a∈xs.map Cell.addr, a∉b.heap.keys)
    (nil_ : ∀ q∈xs, FingerTree.Code.read m.heap q.addr 5=some .nil)
    (cx : Chain m.heap 1 xs) (arg : m.regs 0=.ptr (locate es p)) (pkt : m.regs 1=head xs) (root : m.regs 9=.ptr dir)
    (absent : ∀ q∈xs, q.point∉I.side (!d)) :
    ∃ n ids, (disjointProgram d).Runs m n (22*xs.length+13) (m.heap.keys.card+xs.length) ∧
      (∀ q∈xs, oldAt I es (cells (!d) A B) q=none) ∧
      (∀ q∈xs, Installed n.heap d dir q none (ids q) q.base .nil ∧ ids q∉m.heap.keys) ∧
      (xs.map ids).Nodup ∧ n.heap.keys.card=m.heap.keys.card+xs.length ∧
      n.regs 0=.ptr (locate es p) ∧ n.regs 1=head xs ∧ n.regs 9=.ptr dir ∧
      Patch m.heap n.heap (dir::xs.map Cell.addr) ∧
      (∀i f w,i∉xs.map Cell.addr → (i≠dir ∨ f≠5 ∧ f≠6) →
        FingerTree.Code.read m.heap i f=some w → FingerTree.Code.read n.heap i f=some w) := by
  let ys := cells (!d) A B
  let s := saved m dir (locate es p) xs ys
  obtain ⟨header,first,_,_⟩ := inputs st d ex
  obtain ⟨start,finger,par,hdl,data,ks⟩ := save d m root arg pkt header first
  have patch := stash_patch m.heap dir (locate es p) (head xs)
  obtain ⟨dirAway,_⟩ := dir_apart st d xs new_
  let absent_ : Cell → Option Old := fun _ => none
  have pre (q : Cell) (hq : q∈xs) : Register.Prepared s.heap d dir q none := by
    have ne : q.addr≠dir := fun e => dirAway (e ▸ List.mem_map_of_mem (f:=Cell.addr) hq)
    exact ⟨(unchanged m.heap dir _ _ _ _ (.inl ne)).trans (nil_ q hq),by simp⟩
  have apart : Separate absent_ xs :=
    ((List.pairwise_map (f:=Cell.addr) (R:=(· ≠ ·))).mp cx.nodup).imp (by
      intro a b ne
      simp [absent_,reads,writes,ne,ne.symm])
  obtain ⟨k,ids,register,done_⟩ := Register.run d s dir xs absent_ finger.packet finger.zero par
    (patch.chain cx) (cx.nodup.of_map _) pre apart
  have flat (ys : List Cell) : ys.flatMap (fun q => [q.addr])=ys.map Cell.addr := by
    induction ys with | nil => rfl | cons q qs ih => simp [ih]
  have touched_ : touched absent_ xs=xs.map Cell.addr := by simp [touched,absent_,writes,flat]
  have count_ : newCount absent_ xs=xs.length := by simp [newCount,absent_,count]
  have away : dir∉touched absent_ xs := touched_ ▸ dirAway
  have final_ := restore_run k dir (locate es p) xs done_.end_.2.2 (done_.patch.outside _ _ _ away hdl) (done_.patch.outside _ _ _ away data)
  let n := (k.set 0 (.ptr (locate es p))).set 1 (head xs)
  have full := Fragment.join start (Fragment.join register final_)
  have size : k.heap.keys.card=m.heap.keys.card+xs.length := by rw [done_.size,count_,ks]
  refine ⟨n,ids,full.weaken (by omega) ?_,?_,?_,done_.distinct,size,?_,?_,?_,?_,?_⟩
  · rw [size,count_,ks]; simp
  · intro q hq
    cases e : oldAt I es ys q with
    | none => rfl
    | some o =>
      obtain ⟨mem,eq,_,_⟩ := oldAt_some e
      have inSide : o.cell.point∈I.side (!d) := by rw [←st.side_points]; exact List.mem_map_of_mem mem
      exact False.elim (absent q hq (eq ▸ inSide))
  · intro q hq
    exact ⟨done_.entries q hq,ks ▸ done_.newIds q hq rfl⟩
  · simp [n,Memory.set,Function.update]
  · simp [n,Memory.set]
  · simpa [n,Memory.set,Function.update] using done_.end_.2.2
  · change Patch m.heap k.heap (dir::xs.map Cell.addr)
    simpa only [touched_,List.singleton_append] using patch.trans done_.patch
  · intro i f w free scratch was
    exact done_.patch.outside _ _ _ (touched_ ▸ free) ((unchanged _ _ _ _ i f scratch).trans was)

theorem absent_run {b m : Memory} {I dir l r A B es} (st : Ready b I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (ex : Extends b.heap m.heap) (new_ : ∀ a∈xs.map Cell.addr, a∉b.heap.keys)
    (nil_ : ∀ q∈xs, FingerTree.Code.read m.heap q.addr 5=some .nil)
    (cx : Chain m.heap 1 xs) (arg : m.regs 0=.ptr (locate es p)) (pkt : m.regs 1=head xs) (root : m.regs 9=.ptr dir)
    (absent : ∀ q∈xs, q.point∉I.side (!d)) :
    ∃ n ids, (disjointProgram d).Runs m n (22*xs.length+13) (m.heap.keys.card+xs.length) ∧
      (∀ q∈xs, oldAt I es (cells (!d) A B) q=none) ∧
      (∀ q∈xs, Installed n.heap d dir q none (ids q) q.base .nil ∧ ids q∉m.heap.keys) ∧
      (xs.map ids).Nodup ∧ n.heap.keys.card=m.heap.keys.card+xs.length ∧
      n.regs 0=.ptr (locate es p) ∧ n.regs 1=head xs ∧ n.regs 9=.ptr dir ∧
      Patch m.heap n.heap (dir::xs.map Cell.addr) := by
  obtain ⟨n,ids,run,none_,rows,distinct,size,arg_,packet_,root_,patch,_⟩ :=
    absent_frame st d p xs ex new_ nil_ cx arg pkt root absent
  exact ⟨n,ids,run,none_,rows,distinct,size,arg_,packet_,root_,patch⟩

/-- Direct registration produces the same interface as the general merge scan. -/
theorem exclusive {b m : Memory} {I dir l r A B es} (st : Ready b I dir l r A B es)
    (d : Bool) (p : Point) (xs : List Cell) (ex : Extends b.heap m.heap) (new_ : ∀ a∈xs.map Cell.addr, a∉b.heap.keys)
    (nil_ : ∀ q∈xs, FingerTree.Code.read m.heap q.addr 5=some .nil)
    (cx : Chain m.heap 1 xs) (arg : m.regs 0=.ptr (locate es p)) (pkt : m.regs 1=head xs) (root : m.regs 9=.ptr dir)
    (absent : ∀q∈xs,q.point∉I.side (!d)) :
    let src := oldAt I es (cells (!d) A B)
    ∃ n ids, (disjointProgram d).Runs m n (22*xs.length+13) (m.heap.keys.card+newCount src xs) ∧
      Registered m n d dir (locate es p) xs src ids ∧ newCount src xs=xs.length := by
  dsimp only
  let src := oldAt I es (cells (!d) A B)
  obtain ⟨n,ids,run,none_,rows,unique,size,arg_,pkt_,dir_,patch,fields⟩ :=
    absent_frame st d p xs ex new_ nil_ cx arg pkt root absent
  have flat (ys : List Cell) (no : ∀q∈ys,src q=none) : newCount src ys=ys.length := by
    induction ys with
    | nil => rfl
    | cons q qs ih =>
      change count (src q)+newCount src qs=qs.length+1
      rw [no q List.mem_cons_self,ih (fun v h => no v (.tail _ h))];simp [count,Nat.add_comm]
  have ct := flat xs none_
  refine ⟨n,ids,ct ▸ run,⟨?_,?_,unique,?_,?_,ct ▸ size,arg_,pkt_,dir_,?_,?_⟩,ct⟩
  · intro q hq;simp only [none_ q hq];exact (rows q hq).1
  · intro q hq z eq;rw [none_ q hq] at eq;cases eq
  · exact fun q hq _ => (rows q hq).2
  · refine ⟨patch.payload,patch.previous,fun i f w free => patch.outside i f w ?_⟩
    intro h;exact free (List.mem_append_left _ h)
  · exact fun i f w free _ scratch => fields i f w free scratch
  · exact fun i f w free header _ _ => fields i f w free (.inl header)

end DCH.Merger.Physical.SharedHandle.Discovery
