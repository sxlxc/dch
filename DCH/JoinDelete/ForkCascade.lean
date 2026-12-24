module

public import DCH.JoinDelete.ForkInterval
import Mathlib.Tactic

/-! The tombstone loop calls the same single-erasure program at its own
fork. Its continuation lives in two fields of the open node while the
strictly smaller child uses the register file. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def reload : Code := ops [.read 9 6 11,.assignment (.copy 9 12),.assignment (.clear 13)]
def resume (Q : Bool→Routine 16 9) (M : Bool→Routine 10 9) : Routine 16 9 :=
  .seq 0 (rawProgram Q M) (.seq 0 (forget 6) (reload.code 0))

/-- The resident forest can open a physically identified level occurrence
at the appropriate child. After one replacement, the surrounding forest
and its private continuation rows are still represented. -/
structure OpenSites {σ} (Q : Bool→Routine 16 9) (left right : PhysicalStep σ)
    (d : Directory) (live : Point→Bool) (rep : Storage→ℕ→σ→Inputs→LocatorTable→Prop)
    (forest : Storage→TraversalState σ→Prop) (cap node : ℕ) (low high : List Cell) (pivot : Cell) : Prop where
  flags : ∀ h b, forest h b → ∀ p∈UpperChain b.store,
    FingerTree.Code.read h (d.base p) 3=some (flag (d.base p) (!live p))
  at_ : ∀ (m : Mem) (a : TraversalState σ) (front pending : List Cell) (v : Cell),
    forest m.heap a → Active d node low high pivot m.heap a → m.size≤cap → live v.point=false →
    Thread m.heap node ((low++front)++v::(pending++high)) →
    UpperChain a.store=(low++front).map Cell.point++v.point::(pending++high).map Cell.point →
    m.reg 0=.ptr (d.base v.point) → m.reg 1=.ptr node → m.reg 2=.ptr v.addr →
    ∃ side c sibling time units cache loc childNode below dir tag,
      a=⟨forkAt side c sibling cache loc,time,units⟩ ∧
      Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir
        (low++front) (pending++high) tag ∧
      ∀ b k, Replaced rep d side sibling dir node (low++front) (pending++high) v a b k →
        let h := unwound k (d.base v.point) v.addr
        forest h b ∧ FingerTree.Code.read h node 6=some (ptr (headAddr high)) ∧
        FingerTree.Code.read h node 7=some (.ptr pivot.addr) ∧
        FingerTree.Code.read h pivot.addr 8=some (ptr (lastAddr low)) ∧ Detached d h pivot.point pivot.addr

theorem resume_raw {σ Q M} {ops : Operations σ} {left right d live rep forest cap node low high pivot}
    (native : Replace M ops d rep cap) (opened : OpenSites Q left right d live rep forest cap node low high pivot) :
    TombstoneFlush.Raw (resume Q M) (PathRun ops left right)
      (fun h a => forest h a ∧ Active d node low high pivot h a) d live clock cap node
      (low.map Cell.point) (high.map Cell.point) (ptr (headAddr high)) := by
  intro m a p ps shell valid size _ dead scope_ span base root slot _ _ _
  obtain ⟨i,next,at_,_,_,_,_,here,_⟩ := span
  obtain rfl := Word.ptr.inj at_
  obtain ⟨front,v,pending,thread,pt,addr,suffix,rest,hull⟩ := valid.2.cut scope_ here
  subst p
  subst shell
  obtain ⟨side,c,sibling,time,units,cache,loc,childNode,below,dir,tag,rfl,site,frame⟩ :=
    opened.at_ m a front pending v valid.1 valid.2 size dead thread hull base root slot
  let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
  obtain ⟨k,b,ticks,call,mon,budget,published,updated⟩ := rawProgram_runs native site
  let j := forgotten k (d.base v.point) v.addr
  obtain ⟨pop,smaller⟩ := forget_runs 6 k d v.point v.addr published.retired published.detached
  have rootJ : j.reg 9=.ptr node := published.root
  obtain ⟨ok,right_,pivot_,pred,held⟩ := frame _ _ updated
  change forest j.heap b at ok
  change FingerTree.Code.read j.heap node 6=_ at right_
  obtain ⟨row,lk,edge⟩ := fetch right_
  let n := ((j.put 11 (ptr (headAddr high))).put 12 (.ptr node)).put 13 .nil
  have loaded : reload.exec j=some n := by
    simp [reload,BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,rootJ,edge,lk,n,Store.put,Function.update]
  obtain ⟨xs,th,points,first,bases⟩ := published.level
  have order := published.removed.splice hull
  have whole : Thread k.heap node (low++(front++xs++pending)++high) := by simpa [List.append_assoc] using th
  have level : (low++(front++xs++pending)++high).map Cell.point=UpperChain b.store := by
    simpa [List.append_assoc,points] using order.symm
  obtain ⟨_,baseLive,_,_⟩ := published.detached.payload.2
  have header : node≠v.addr := fun e => (List.nodup_cons.mp thread.unique).1 (e ▸
    List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have after_ : Thread j.heap node (low++(front++xs++pending)++high) := unwound_thread _ published.detached whole header
    (fun q hq e => published.removed.absent (e ▸ upperVertices_subset _ (mem_upperChain.mp (level ▸ List.mem_map_of_mem hq))))
    (Finmap.mem_of_lookup_eq_some baseLive)
  have owns (q) (hq : q∈front++xs++pending) : q.base=d.base q.point := by
    rcases List.mem_append.mp hq with before|after_
    · rcases List.mem_append.mp before with hc|hc
      · exact rest _ (List.mem_append_left _ hc)
      · exact bases _ hc
    · exact rest _ (List.mem_append_right _ after_)
  have counter : FingerTree.Code.read j.heap node 2=some (.scalar (UpperChain b.store).length) := by
    change FingerTree.Code.read ((setField k.heap (d.base v.point) 5 .nil).erase v.addr) node 2=_
    rw [show FingerTree.Code.read ((setField k.heap (d.base v.point) 5 .nil).erase v.addr) node 2=
      FingerTree.Code.read (setField k.heap (d.base v.point) 5 .nil) node 2 from by simp [FingerTree.Code.read,Finmap.lookup_erase_ne header],
      SharedHandle.read_set_other _ _ _ _ _ _ (.inr (by decide : (2 : Fin 9)≠5))]
    exact published.count
  have active : Active d node low high pivot j.heap b := ⟨pivot_,right_,pred,held,counter,_,after_,level,owns⟩
  have region : Thread j.heap node ((low++front)++(xs++pending)++high) := by simpa [List.append_assoc] using after_
  have guarded := span_of_thread (d:=d) (live:=live) (low++front) (xs++pending) high region
    (fun q hq => owns _ (by rw [List.append_assoc];exact List.mem_append_right _ hq)) (fun q hq => opened.flags j.heap b ok q.point (by
      rw [←level];apply List.mem_map_of_mem;apply List.mem_append_left;apply List.mem_append_right;rw [List.append_assoc];exact List.mem_append_right _ hq))
  have cursor : k.reg 0=firstWord (xs++pending) (headAddr high) := by
    rw [first];cases xs <;> cases pending <;> rfl
  have delta := Routine.seq_runs 0 call (Routine.seq_runs 0 pop (reload.sound 0 loaded).1)
  refine ⟨n,b,_,delta.mono le_rfl (max_le le_rfl (max_le call.output_size (pop.output_size.trans call.output_size))),?_,mon,⟨ok,active⟩,
    published.step_,published.removed,?_,by simp [n,Store.put,Function.update],by simp [n,Store.put,Function.update],by simp [n,Store.put]⟩
  · change ticks+1+(11+1+6)+36*(newlyVisible a.store b.store).length≤clock b-clock a
    change ticks+36*(newlyVisible a.store b.store).length+100≤clock b-clock a at budget
    omega
  · change TombstoneFlush.Span j.heap d live node _ _ (n.reg 0)
    rw [show n.reg 0=k.reg 0 from by rfl,cursor]
    simpa only [List.map_append,points,suffix] using guarded

/-- Complete a deletion at an ordinary internal fork, including any number
of newly exposed dead points. Every call on this level executes the
physical single-erasure program with the selected smaller checked child. -/
theorem checked_from_sites {σ Q M} {ops : Operations σ} {left right d live rep cap}
    (native : Replace M ops d rep cap) {m side c sibling time units cache loc v node childNode below dir pre post tag}
    (site : Site Q left right d live rep cap m side c sibling time units cache loc v node childNode below dir pre post tag)
    (forest : Storage→TraversalState σ→Prop)
    (reopen : ∀ b h, Replaced rep d side sibling dir node pre post v
      ⟨forkAt side c sibling cache loc,time,units⟩ b h → forest (setField (setField h node 6 (ptr (headAddr post))) node 7 (.ptr v.addr)) b)
    (extend_ : ∀ h k b,Extends h k → forest h b → forest k b)
    (opened : OpenSites Q left right d live rep forest cap node pre post v) (l r : Form) :
    let a : TraversalState σ := ⟨forkAt side c sibling cache loc,time,units⟩
    ∃ n b, (checked Q M (resume Q M)).Runs m n (clock b-clock a) (cap+(newlyVisible a.store b.store).length) ∧
      clock a≤clock b ∧ CheckedRun ops live (.branch false l r) left right a v.point b (newlyVisible a.store b.store) ∧
      Removal live a.store b.store v.point ∧ (∀ p∈newlyVisible a.store b.store,live p=true) ∧
      Packet d n.heap (newlyVisible a.store b.store) (n.reg 0) ∧ n.reg 2=.ptr v.addr ∧ forest n.heap b ∧ Detached d n.heap v.point v.addr :=
  checked_runs native site forest reopen extend_ (resume_raw native opened) l r

end DCH.JoinDelete.Physical.ForkPath
