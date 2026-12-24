module

public import DCH.Merger.Machine.DiscoveredState
import Mathlib.Tactic

/-! Frame for the routed source splice, including the opposite thread.
The only forward/backward links patched are those of the fresh packet,
its two neighboring source shells and its own source header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def localAddrs (root : ℕ) (pre post xs : List Cell) := root::(pre++post++xs).map Cell.addr

structure Spliced (m n : Memory) (d : Bool) (root a : ℕ) (old : Cell) (pre post xs : List Cell) : Prop where
  source : Thread n.heap root (pre++xs++post)
  handle : n.regs 0=.ptr a
  directory : n.regs 9=m.regs 9
  keys : n.heap.keys=m.heap.keys
  payload : ∀ v, HasPayload m.heap v → HasPayload n.heap v
  field : ∀ i f, (i∉localAddrs root pre post xs ∨ (f≠1 ∧ f≠8)) →
    (i∉xs.map Cell.addr ∨ f≠3 ∧ f≠4 ∧ f≠8) → (i≠root ∨ f≠5) →
    FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f

theorem splice_run {m : Memory} {d : Bool} {dir a b : ℕ} {headers : Bool → ℕ} {old : Cell} {o : Owners} {pre post xs : List Cell}
    (directory : Directory m.heap dir headers) (fields : Fields m.heap a b o) (owner : o.atSide d=some old)
    (arg : m.regs 0=.ptr a) (reg : m.regs 9=.ptr dir) (packet : m.regs 1=head xs)
    (src : Thread m.heap (headers d) (pre++old::post)) (input : Chain m.heap 1 xs)
    (apart : (xs.map Cell.addr).Disjoint (headers d::(pre++old::post).map Cell.addr)) :
    ∃ n, (spliceF d).Runs m n (7*xs.length+30) m.heap.keys.card ∧ Spliced m n d (headers d) a old pre post xs := by
  obtain ⟨n,go,thread,arg',dir',keys,_,u,result,heap⟩ := route_splice_detailed d m directory fields owner arg reg packet src input apart
  let root := headers d
  let z := routed m a root old.addr
  have source : Thread z.heap root (pre++old::post) := thread_set src _ _ 5 (by decide)
  have fresh : Chain z.heap 1 xs := chain_set input _ _ 5 (by decide)
  have side (i : ℕ) (f : Fin 9) (ok : i≠root ∨ f≠5) : FingerTree.Code.read z.heap i f=FingerTree.Code.read m.heap i f := read_set_other _ _ _ _ _ _ ok
  have before (v : Cell) (h : HasPayload m.heap v) : HasPayload z.heap v :=
    ⟨(side _ 0 (.inr (by decide))).trans h.1,base_copy h.2 (fun f hf => side _ _ (.inr (by rcases hf with rfl|rfl <;> decide)))⟩
  refine ⟨n,go,thread,arg',dir'.trans reg.symm,keys,fun v h => heap ▸ result.payload source fresh v (before v h),?_⟩
  intro i f link row sh
  rw [heap,←side _ _ sh]
  rcases link with outside|safe
  · obtain ⟨h,fr,_,after⟩ := result.written
    have prev i (hi : i∈lastAddr pre) : i∈(pre++old::post).map Cell.addr := by
      rw [List.map_append];exact List.mem_append_left _ (lastAddr_mem hi)
    have nxt i (hi : i∈headAddr post) : i∈(pre++old::post).map Cell.addr := by
      rw [List.map_append,List.map_cons];exact List.mem_append_right _ (.tail _ (headAddr_mem hi))
    have l := maybeLive source prev
    have r := maybeLive source nxt
    have linked_ := linked_read (h:=h) root (lastAddr pre) (headAddr post) xs (fr.keys ▸ l) (fr.keys ▸ r)
      (fun j hj => fr.keys ▸ fresh.live _ (lastAddr_mem hj)) i f
    have noRoot : i≠root := fun eq => outside (List.mem_cons.mpr (.inl eq))
    have noCell (k : ℕ) (in_ : k∈(pre++post++xs).map Cell.addr) : i≠k := fun eq => outside (.tail _ (eq ▸ in_))
    have noL : i≠(lastAddr pre).getD root := by
      cases h : lastAddr pre with
      | none => exact noRoot
      | some k => exact noCell _ (by simp only [List.map_append,List.mem_append];exact .inl (.inl (lastAddr_mem h)))
    have noR : i≠(headAddr post).getD root := by
      cases h : headAddr post with
      | none => exact noRoot
      | some k => exact noCell _ (by simp only [List.map_append,List.mem_append];exact .inl (.inr (headAddr_mem h)))
    have noTail : i∉lastAddr xs := fun h => noCell _ (by rw [List.map_append];exact List.mem_append_right _ (lastAddr_mem h)) rfl
    rw [after,linked_]
    simpa [noL,noR,noTail] using fr.field i f row
  · exact splice_fields result i f safe row

theorem Spliced.thread {m n d root a old pre post xs r v} (st : Spliced m n d root a old pre post xs)
    (src : Thread m.heap r v) (away : (r::v.map Cell.addr).Disjoint (localAddrs root pre post xs)) : Thread n.heap r v := by
  have fields (i : ℕ) (hi : i∈r::v.map Cell.addr) (f : Fin 9) : FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
    have out := away hi
    exact st.field i f (.inl out) (.inl (fun h => out (.tail _ (by rw [List.map_append];exact List.mem_append_right _ h))))
      (.inl (fun eq => out (List.mem_cons.mpr (.inl eq))))
  have forward := src.forward.copy (fun i hi => fields i hi 1)
  exact ⟨forward,src.backward.copy (fun i hi => fields i (by simpa only [List.mem_cons,List.mem_reverse] using hi) 8),
    src.unique,build_chain _ forward.2 (fun q h => st.payload q (Chain.hasPayload src.cells h))⟩

end DCH.Merger.Physical.TwoSource
