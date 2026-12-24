module

public import DCH.Merger.Machine.FlagStep
import Mathlib.Tactic

/-! The real pointer walk obtains source records from the geometric
union chain, dereferences stable handles, and publishes precisely the
first exposures. Output erasure preserves the new visibility flags. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.VisibleFlags
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice MarkStorage
open Publish (Allocated)

theorem allocated_read {h k : Storage} {ids a f w} (al : Allocated h k ids) (old : FingerTree.Code.read h a f=some w) :
    FingerTree.Code.read k a f=some w := Extends.read (fun _ _ l => al.lookup l) old

def stepBase (base : Storage) (z : Row) := if z.seen then base else mark base z.handle
def stepOut (acc : List ℕ) (z : Row) := if z.seen then acc else z.handle::acc

theorem iteration {N} {code : Link.Bytecode N} {start : Fin N} (z : Row) (dir : ℕ) (m : Memory) (base : Storage)
    (ids acc : List ℕ) (al : Allocated base m.heap ids) (nodes : Nodes (standard code start) m.heap (m.regs 2) ids acc)
    (valid : Valid base dir [z]) (next : Word) (link : FingerTree.Code.read base z.shell 7=some next)
    (pos : m.regs 0=.ptr z.shell) (zero : m.regs 3=.nil) :
    ∃ (v : Memory) (ns : List ℕ), Trace (machine blocks) (At 0 m) (At 0 v) 13 (m.heap.keys.card+(if z.seen then 0 else 1)) ∧
      Allocated (stepBase base z) v.heap ns ∧ Nodes (standard code start) v.heap (v.regs 2) ns (stepOut acc z) ∧
      v.regs 0=next ∧ v.regs 3=.nil ∧ v.regs 9=.ptr dir ∧ v.heap.keys.card=m.heap.keys.card+(if z.seen then 0 else 1) := by
  obtain ⟨sh,dh,fl⟩ := valid z List.mem_cons_self
  have probed := probe m z dir (allocated_read al sh) (allocated_read al dh) (allocated_read al fl) pos zero
  let n := pointAt m z dir
  have p0 : n.regs 0=.ptr z.shell := by simp [n,pointAt,Memory.set,Function.update,pos]
  have p2 : n.regs 2=m.regs 2 := by simp [n,pointAt,Memory.set,Function.update]
  have p3 : n.regs 3=.nil := by simp [n,pointAt,Memory.set,Function.update,zero]
  have p9 : n.regs 9=.ptr dir := by simp [n,pointAt,Memory.set,Function.update]
  have size : n.heap.keys.card=m.heap.keys.card := rfl
  by_cases seen : z.seen
  · simp only [seen,ite_true] at probed
    have advance_ := advance n z next p0 (allocated_read al link)
    let v := n.set 0 next
    refine ⟨v,ids,(probed.then_ advance_).weaken (by decide) (by simp [seen,size]),by simpa [v,n,pointAt,Memory.set,stepBase,seen] using al,?_,
      by simp [v,Memory.set],by simp [v,Memory.set,Function.update,p3],by simp [v,Memory.set,Function.update,p9],by simp [v,Memory.set,seen,size]⟩
    change Nodes (standard code start) m.heap (v.regs 2) ids _
    simpa [v,Memory.set,Function.update,stepOut,seen,p2] using nodes
  · simp only [seen] at probed
    obtain ⟨published_,ns,al',nodes',reg⟩ := publish z n base ids acc al (p2 ▸ nodes) (valid.live List.mem_cons_self)
      (by simp [n,pointAt,Memory.set,Function.update])
    let k := published n z
    have next' : FingerTree.Code.read (mark base z.handle) z.shell 7=some next := by
      simpa [mark,set_read (valid.live List.mem_cons_self)] using link
    have advance_ := advance k z next ((reg 0 (by decide) (by decide)).trans p0) (allocated_read al' next')
    have fresh : k.heap.keys.card=n.heap.keys.card+1 := by
      change ((mark n.heap z.handle).insert _ _).keys.card=_
      rw [insertKeys,Finset.card_insert_of_notMem (show ({n with heap:=mark n.heap z.handle} : Memory).fresh∉(mark n.heap z.handle).keys from Memory.fresh_absent _),mark,set_keys]
    let v := k.set 0 next
    have ps : v.regs 2=k.regs 2 := by simp [v,Memory.set,Function.update]
    refine ⟨v,ns,((probed.then_ published_).then_ advance_).weaken (by decide) (by simp [seen,fresh,size]),
      by change Allocated (stepBase base z) k.heap ns; simpa [stepBase,seen,k] using al',?_,by simp [v,Memory.set],?_,?_,?_⟩
    · change Nodes (standard code start) k.heap (v.regs 2) ns _
      rw [ps]; simpa [stepOut,seen] using nodes'
    · change (Function.update k.regs 0 next) 3=.nil
      simpa [Function.update,p3] using reg 3 (by decide) (by decide)
    · change (Function.update k.regs 0 next) 9=.ptr dir
      simpa [Function.update,p9] using reg 9 (by decide) (by decide)
    · simpa [v,Memory.set,seen,size] using fresh

set_option maxHeartbeats 2000000 in
theorem run {N} {code : Link.Bytecode N} {start : Fin N} (xs : List Row) (dir : ℕ) (base : Storage)
    (valid : Valid base dir xs) (chain : Links base 7 (xs.map Row.shell) .nil)
    (unique : (xs.map Row.handle).Nodup) (apart : (xs.map Row.handle).Disjoint (xs.map Row.shell))
    (m : Memory) (ids acc : List ℕ) (al : Allocated base m.heap ids) (nodes : Nodes (standard code start) m.heap (m.regs 2) ids acc)
    (current : m.regs 0=nextAt (xs.map Row.shell) .nil) (zero : m.regs 3=.nil) :
    ∃ (v : Memory) (ns : List ℕ), Trace (machine blocks) (At 0 m) (At 4 v) (13*xs.length+1) (m.heap.keys.card+(ordered xs).length) ∧
      Allocated (marked base xs) v.heap ns ∧ Nodes (standard code start) v.heap (v.regs 2) ns ((ordered xs).reverse++acc) ∧
      v.regs 9=(if xs=[] then m.regs 9 else .ptr dir) := by
  induction xs generalizing base m ids acc with
  | nil =>
    have s := block blocks (b:=0) (dst:=4) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,current,nextAt,zero])
    exact ⟨m,ids,by simpa [ordered,blocks] using s,al,by simpa [ordered] using nodes,by simp⟩
  | cons z zs ih =>
    have singleton : Valid base dir [z] := by intro x hx; obtain rfl := List.mem_singleton.mp hx; exact valid _ List.mem_cons_self
    have dis : z.handle∉zs.map Row.shell := fun h => apart List.mem_cons_self (.tail _ h)
    let next := nextAt (zs.map Row.shell) .nil
    obtain ⟨u,us,step,al',nd',cur,nul,directory,size⟩ := iteration z dir m base ids acc al nodes singleton next chain.1 current zero
    have sv : Valid (stepBase base z) dir zs := by
      unfold stepBase; split
      · exact valid.tail
      · exact valid.after_mark (List.nodup_cons.mp unique).1 dis
    have sc : Links (stepBase base z) 7 (zs.map Row.shell) .nil := by
      apply chain.2.copy
      intro a _
      unfold stepBase; split <;> first | rfl | simp [mark,set_read (valid.live List.mem_cons_self)]
    obtain ⟨v,ns,tail_,all_,res,root⟩ := ih _ sv sc (List.nodup_cons.mp unique).2
      (fun i hi hj => apart (.tail _ hi) (.tail _ hj)) u us (stepOut acc z) al' nd' cur nul
    refine ⟨v,ns,(step.then_ tail_).weaken (by simp; omega) ?_,all_,?_,?_⟩
    · cases e : z.seen <;> simp [ordered,e,size]; omega
    · cases e : z.seen <;> simpa [ordered,stepOut,e] using res
    · rw [root]; simp [directory]

end DCH.Merger.Physical.VisibleFlags
