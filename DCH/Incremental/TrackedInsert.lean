module

public import DCH.Incremental.TrackedChain
import Mathlib.Tactic

/-! Insertion into an independently reclaimable region of a shared heap.
The size bound counts the owned rows, and the caller retains its complete
records including its own ownership metadata. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.TrackedChain
open PointerMachine Protection Arena RecordFields Columns.TreeMachine NeighborPayload
open scoped Classical

def insertPoint : Routine 30 6 := .seq (head 26) ((ClearRegisters.code scratch).code (head 26)) (Arena.program AddPointMachine.step)
def credit (T : Incremental.Tree) (n : ℕ) := 18*AddPointMachine.potential T n
def rate := 18*26*AddPointMachine.factor+47

theorem insert_runs {xs ids read t S} (s : State) (p : Point) (idx : Index s.heap xs ids read t)
    (rep : Rep (contents read t) S) (fresh : p∉S) (ptr : s.reg (port 0)=root t)
    (x : s.reg (port 1)=.scalar p.1) (y : s.reg (port 2)=.scalar p.2)
    (hd : s.reg (head 26)=front xs .nil) (zero : s.reg (null 26)=.nil) :
    ∃ u ys js g w cost,insertPoint.Runs s u cost (s.size+6) ∧ Index u.heap ys js g w ∧
      Rep (contents g w) (insert p S) ∧ u.reg (port 0)=root w ∧
      u.reg (head 26)=front ys .nil ∧ u.reg (null 26)=.nil ∧ ys.length≤xs.length+6 ∧
      outside u.heap ys=outside s.heap xs ∧ (∀i∈outside s.heap xs,u.heap.lookup i=s.heap.lookup i) ∧
      cost+credit (contents g w) (insert p S).card≤credit (contents read t) S.card+rate*logBudget S.card := by
  let a := localStore (scrub s)
  let D := outside s.heap xs
  let G := protectedRows a.heap t ids
  have start : a.size=s.size := by simp [a,localStore,scrub,ClearRegisters.clean,Store.size]
  have keep (i : Fin 26) (small : i.val<3) : a.reg i=s.reg (port i) := by
    simp [a,localStore,scrub,ClearRegisters.clean,show ¬ (3 ≤ i.val) by omega]
  obtain ⟨b,w,js,g,k,first,rt,change,rep',_,time⟩ := AddPointMachine.insert_runs a p idx.chain rep fresh
    ((keep 0 (by decide)).trans ptr) ((keep 1 (by decide)).trans x) ((keep 2 (by decide)).trans y)
  obtain ⟨u,f,ys,view,guarded,_,_,actual,frame⟩ := Arena.runs _ first (idx.view hd zero) (safe_input idx p ptr x y) idx.covers
  have ph : project u.heap=b.heap := by rw [view.heap,project_heap]
  have foreign : D⊆b.heap.keys := Finset.Subset.trans idx.covers guarded.live
  have partition : outside u.heap ys=D := by
    change u.heap.keys\ys.toFinset=D
    rw [view.heap,RecordFields.keys,view.region.keys]
    exact Finset.sdiff_sdiff_eq_self foreign
  have touched (i) (hi : i∈D) : i∉names w ∧ i∉js := by
    obtain ⟨alive,apart⟩ := Finset.mem_sdiff.mp (idx.covers hi)
    have miss : i∉names t := fun mem => apart (Finset.mem_union_left _ mem)
    exact ⟨(change.frame i miss alive).2,change.catalog_frame i miss alive (fun mem => apart (Finset.mem_union_right _ mem))⟩
  have newIndex : Index u.heap ys js g w := by
    refine ⟨ph ▸ change.chain,view.managed,?_⟩
    intro i hi
    rw [view.region.keys]
    rcases Finset.mem_union.mp hi with ht | hp
    · exact Finset.mem_sdiff.mpr ⟨change.chain.index.stored.live ht,fun in_ => (touched i in_).1 ht⟩
    · exact Finset.mem_sdiff.mpr ⟨change.chain.catalog.live hp,fun in_ => (touched i in_).2 hp⟩
  have init := ClearRegisters.runs s scratch (head 26)
  have full := Routine.seq_runs (head 26) init actual
  have size : ys.length+D.card=b.size := by
    rw [←List.toFinset_card_of_nodup view.region.nodup,view.region.keys]
    exact Finset.card_sdiff_add_card_eq_card foreign
  have sz₀ : D.card+xs.length=s.size := by
    rw [←List.toFinset_card_of_nodup idx.managed.nodup];exact Finset.card_sdiff_add_card_eq_card idx.managed.live
  have sz₁ := first.output_size
  have charge := Nat.mul_le_mul_left 18 time
  have budget : 1≤logBudget S.card := Nat.le_add_right 1 _
  refine ⟨u,ys,js,g,w,47+18*k,full.mono (by change 46+1+18*k≤_;omega) (by rw [start];omega),
    newIndex,rep',(view.ports 0).trans rt,view.first,view.zero,by omega,partition,frame,?_⟩
  unfold rate credit
  nlinarith only [charge,Nat.mul_le_mul_left 47 budget]

end DCH.Incremental.TrackedChain
