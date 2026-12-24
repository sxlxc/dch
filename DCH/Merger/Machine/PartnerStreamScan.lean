module

public import DCH.Merger.Machine.PartnerMark
public import DCH.Merger.Machine.ReverseVisible
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic

/-! A single native loop annotates all new shells with the actual opposite
occurrences. Cost depends on consumed opposite columns and excludes the
uninspected suffix; common columns with unequal heights are handled. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Partners
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

structure Found (m n : Memory) (xs ys tail : List Cell) : Prop where
  finger : Finger n [] tail
  suffix : tail.IsSuffix ys
  empty : xs=[] → tail=ys
  keys : n.heap.keys=m.heap.keys
  parent : n.regs 9=m.regs 9
  marks : ∀ q∈xs, FingerTree.Code.read n.heap q.addr 5=some (ptr ((partner q.point ys).map Cell.addr))
  field : ∀ a f, (a∉xs.map Cell.addr ∨ f≠5) → FingerTree.Code.read n.heap a f=FingerTree.Code.read m.heap a f
  consumed : ∃ pre,ys=pre++tail ∧ ∀b∈pre,∃q∈xs,b.point.1<q.point.1

theorem scan (m : Memory) (xs ys : List Cell) (init : Finger m xs ys)
    (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys)
    (ox : Alignment.Increasing xs) (oy : Alignment.Increasing ys) :
    ∃ n tail, Walk 0 10 m n (16*xs.length+6*(ys.length-tail.length)+1) ∧ Found m n xs ys tail := by
  induction xs generalizing m ys with
  | nil =>
    have halt_ := block blocks (b:=0) (dst:=10) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,init.packet,init.zero,head])
    exact ⟨m,ys,by simpa [blocks] using halt_,init,⟨[],rfl⟩,fun _ => rfl,rfl,rfl,by simp,fun _ _ _ => rfl,⟨[],rfl,by simp⟩⟩
  | cons q qs ih =>
    let ys' := rest q.point ys
    let v := hit q.point ys'
    have part : ys'.IsSuffix ys := List.dropWhile_suffix _
    have answer_ : v=partner q.point ys := hit_eq oy
    obtain ⟨u,load,hu,starting,du⟩ := begin_ m q qs ys init (Chain.hasPayload cx List.mem_cons_self)
    obtain ⟨s,compare,hs,comparing,ds⟩ := probe u q ys starting (hu ▸ cy)
    have heap : s.heap=m.heap := hs.trans hu
    let k := written s q qs v
    obtain ⟨update,ready,dk⟩ := mark s q qs ys' comparing (heap ▸ cx)
    have kheap : k.heap=setField s.heap q.addr 5 (ptr (v.map Cell.addr)) := rfl
    have kkeys : k.heap.keys=m.heap.keys := by rw [kheap,set_keys,heap]
    have order := List.pairwise_cons.mp ox
    obtain ⟨n,tail,loop,done_⟩ := ih k ys' ready (chain_set _ _ _ (heap ▸ cx.tail))
      (chain_set _ _ _ (heap ▸ chain_rest _ _ _ cy)) order.2 (oy.sublist part.sublist)
    have back : ((ys.length-ys'.length)+(ys'.length-tail.length))=ys.length-tail.length := by
      have := part.length_le
      have := done_.suffix.length_le
      omega
    have linked := ((load.then_ compare).then_ update).then_ loop
    have time : 5+(6*(ys.length-ys'.length)+7)+4+(16*qs.length+6*(ys'.length-tail.length)+1)=
        16*(q::qs).length+6*(ys.length-tail.length)+1 := by simp only [List.length_cons]; omega
    have cap : max (max (max m.heap.keys.card u.heap.keys.card) s.heap.keys.card) k.heap.keys.card=m.heap.keys.card := by rw [hu,heap,kkeys];simp
    refine ⟨n,tail,?_,done_.finger,done_.suffix.trans part,(by simp),done_.keys.trans kkeys,done_.parent.trans (dk.trans (ds.trans du)),?_,?_,?_⟩
    · change Trace _ _ _ (5+(6*(ys.length-ys'.length)+7)+4+(16*qs.length+6*(ys'.length-tail.length)+1))
        (max (max (max m.heap.keys.card u.heap.keys.card) s.heap.keys.card) k.heap.keys.card) at linked
      rwa [time,cap] at linked
    · intro x h
      rcases List.mem_cons.mp h with rfl|mem
      · have away := (List.nodup_cons.mp cx.nodup).1
        rw [done_.field _ _ (.inl away),kheap,answer_]
        have live : x.addr∈s.heap.keys := heap ▸ cx.live x.addr (List.mem_map_of_mem List.mem_cons_self)
        simp [set_read live]
      · rw [done_.marks x mem,find_rest (le_of_lt (order.1 x mem))]
    · intro a f safe
      rw [done_.field a f (safe.imp_left (fun ne ha => ne (List.mem_cons_of_mem _ ha))),kheap]
      rw [read_set_other _ _ _ _ _ _ (safe.imp_left (fun ne eq => ne (by simp [eq]))),heap]
    · obtain ⟨middle,split,upper⟩ := done_.consumed
      let prefix_ := ys.takeWhile (fun c => decide (c.point.1<q.point.1))
      have start : prefix_++ys'=ys := List.takeWhile_append_dropWhile
      refine ⟨prefix_++middle,by rw [List.append_assoc,←split,start],?_⟩
      intro b hm
      rcases List.mem_append.mp hm with lo|later
      · exact ⟨q,List.mem_cons_self,of_decide_eq_true (List.mem_takeWhile_imp (p:=fun c : Cell => decide (c.point.1<q.point.1)) lo)⟩
      · obtain ⟨x,m,lt⟩ := upper b later;exact ⟨x,.tail _ m,lt⟩

/-- A source prefix may be skipped when the old certificate rules out
every shared coordinate there. Fresh columns may overlap that prefix. -/
theorem window_excluding {prefix_ ys xs : List Cell} (m : Memory) (init : Finger m xs ys)
    (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys) (ox : Alignment.Increasing xs) (oy : Alignment.Increasing ys)
    (miss : ∀ q∈xs, ∀ u∈prefix_, u.point≠q.point) :
    ∃ n tail, Walk 0 10 m n (16*xs.length+6*(ys.length-tail.length)+1) ∧ Found m n xs ys tail ∧
      ∀ q∈xs, FingerTree.Code.read n.heap q.addr 5=some (ptr ((partner q.point (prefix_++ys)).map Cell.addr)) := by
  obtain ⟨n,tail,run,out⟩ := scan m xs ys init cx cy ox oy
  refine ⟨n,tail,run,out,fun q h => ?_⟩
  have none_ : partner q.point prefix_=none := List.find?_eq_none.mpr (fun v hv => by
    simp [miss q h v hv])
  simpa [partner,List.find?_append,show prefix_.find? (fun v => decide (v.point=q.point))=none from none_] using out.marks q h

/-- If the opposite finger starts in a larger chain, the skipped prefix
can be omitted when its columns precede the fresh packet. -/
theorem window {prefix_ ys xs : List Cell} (m : Memory) (init : Finger m xs ys)
    (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys) (ox : Alignment.Increasing xs) (oy : Alignment.Increasing ys)
    (before : ∀ q∈xs, ∀ u∈prefix_, u.point.1<q.point.1) :
    ∃ n tail, Walk 0 10 m n (16*xs.length+6*(ys.length-tail.length)+1) ∧ Found m n xs ys tail ∧
      ∀ q∈xs, FingerTree.Code.read n.heap q.addr 5=some (ptr ((partner q.point (prefix_++ys)).map Cell.addr)) :=
  window_excluding m init cx cy ox oy (fun q h u hm eq => (before q h u hm).ne (congrArg Prod.fst eq))

end DCH.Merger.Physical.SharedHandle.Partners
