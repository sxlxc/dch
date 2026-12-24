module

public import DCH.Merger.Machine.SpliceLayout
import Mathlib.Tactic

/-! The same physical source repair preserves every base point, including
caller bases shared between different source shells. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code

def HasPayload (h : Storage) (q : Cell) := FingerTree.Code.read h q.addr 0=some (.ptr q.base) ∧ Base h q

theorem Chain.hasPayload {h : Storage} {f xs} (s : Chain h f xs) {q : Cell} (hq : q∈xs) : HasPayload h q := by
  obtain ⟨⟨r,lk,base⟩,data⟩ := StaticCreate.row_of_mem s hq
  exact ⟨by simp [FingerTree.Code.read,lk,base],data⟩

theorem build_chain {h : Storage} (xs : List Cell) (links : Links h 1 (xs.map Cell.addr) .nil)
    (owned : ∀ q∈xs, HasPayload h q) : Chain h 1 xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨row,lk,addr⟩ := fetch (owned q List.mem_cons_self).1
    have next : row 1=head qs := by
      have read_ := links.1
      change FingerTree.Code.read h q.addr 1=some (nextAt (qs.map Cell.addr) .nil) at read_
      cases qs <;> simpa [FingerTree.Code.read,nextAt,head,lk] using read_
    exact ⟨_,lk,addr,next,(owned q List.mem_cons_self).2,ih links.2 fun p h => owned p (.tail _ h)⟩

theorem base_not_shell {h : Storage} {b : Cell} (ok : Base h b) {q : Cell} (w : HasPayload h q) : b.base≠q.addr := by
  obtain ⟨r,lk,x,_⟩ := ok
  intro eq
  have := w.1
  rw [←eq] at this
  simp [FingerTree.Code.read,lk,x] at this

theorem base_not_header {h : Storage} {b : Cell} (ok : Base h b) {root : ℕ} {xs : List Cell} (src : Thread h root xs) :
    b.base≠root := by
  obtain ⟨r,lk,_,y⟩ := ok
  intro eq
  have got := src.forward.1
  change FingerTree.Code.read h root 1=some (nextAt (xs.map Cell.addr) .nil) at got
  rw [←eq] at got
  cases xs <;> simp [FingerTree.Code.read,lk,y,nextAt] at got

theorem headAddr_mem {xs : List Cell} {i : ℕ} (h : i∈headAddr xs) : i∈xs.map Cell.addr := by
  cases xs with
  | nil => cases h
  | cons q qs => exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)

theorem maybeLive {h : Storage} {root : ℕ} {xs : List Cell} (t : Thread h root xs)
    {a : Option ℕ} (here : ∀ i∈a, i∈xs.map Cell.addr) : a.getD root∈h.keys := by
  cases a with
  | none =>
    obtain ⟨_,lk,_⟩ := fetch t.forward.1
    exact Finmap.mem_of_lookup_eq_some lk
  | some i => exact t.cells.live i (here i rfl)

theorem Result.payload {d : Bool} {m n : Memory} {root : ℕ} {pre post fresh : List Cell} {old : Cell}
    (s : Result d m n root old.addr (lastAddr pre) (headAddr post) fresh)
    (src : Thread m.heap root (pre++old::post)) (packet : Chain m.heap 1 fresh) (q : Cell) (aq : HasPayload m.heap q) : HasPayload n.heap q := by
  obtain ⟨h,frame,_,postHeap⟩ := s.written
  let l := lastAddr pre
  let r := headAddr post
  have leftMem : ∀ i∈l, i∈(pre++old::post).map Cell.addr := by
    intro i hi; rw [List.map_append]; exact List.mem_append_left _ (lastAddr_mem hi)
  have rightMem : ∀ i∈r, i∈(pre++old::post).map Cell.addr := by
    intro i hi; rw [List.map_append,List.map_cons]; exact List.mem_append_right _ (.tail _ (headAddr_mem hi))
  have physical := linked_read (h:=h) root l r fresh (frame.keys ▸ maybeLive src leftMem)
    (frame.keys ▸ maybeLive src rightMem) (fun i hi => frame.keys ▸ packet.live _ (lastAddr_mem hi))
  have zero (a : ℕ) : FingerTree.Code.read n.heap a 0=FingerTree.Code.read m.heap a 0 := by
    rw [postHeap,physical]
    simpa using frame.field a 0 (.inr (by decide))
  have noLeft : q.base≠l.getD root := by
    cases eq : l with
    | none => exact base_not_header aq.2 src
    | some i =>
      obtain ⟨u,hu,uid⟩ := List.mem_map.mp (leftMem i eq)
      exact uid ▸ base_not_shell aq.2 (Chain.hasPayload src.cells hu)
  have noLast : q.base∉lastAddr fresh := by
    intro yes
    obtain ⟨v,hv,vid⟩ := List.mem_map.mp (lastAddr_mem yes)
    exact base_not_shell aq.2 (Chain.hasPayload packet hv) vid.symm
  have one : FingerTree.Code.read n.heap q.base 1=FingerTree.Code.read m.heap q.base 1 := by
    rw [postHeap,physical]
    simpa [noLeft,noLast] using frame.field q.base 1 (.inr (by decide))
  obtain ⟨row,lk,x,y⟩ := aq.2
  have ox : FingerTree.Code.read m.heap q.base 0=some (.scalar q.point.1) := by simp [FingerTree.Code.read,lk,x]
  have oy : FingerTree.Code.read m.heap q.base 1=some (.scalar q.point.2) := by simp [FingerTree.Code.read,lk,y]
  obtain ⟨v,lv,vx⟩ := fetch ((zero q.base).trans ox)
  have vy := one.trans oy
  exact ⟨(zero _).trans aq.1,v,lv,vx,by simpa [FingerTree.Code.read,lv] using vy⟩

theorem Thread.replace {d : Bool} {m n : Memory} {root : ℕ} {pre post fresh : List Cell} {old : Cell}
    (src : Thread m.heap root (pre++old::post)) (packet : Chain m.heap 1 fresh)
    (apart : (fresh.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr))
    (res : Result d m n root old.addr (lastAddr pre) (headAddr post) fresh) :
    Thread n.heap root (pre++fresh++post) := by
  obtain ⟨f,r⟩ := thread_links src packet apart res
  refine ⟨f,r,?_,build_chain _ f.2 ?_⟩
  · have oldNd : ((root::pre.map Cell.addr)++old.addr::post.map Cell.addr).Nodup := by simpa using src.unique
    have nd := List.nodup_append.mp oldNd
    have a : (fresh.map Cell.addr).Disjoint (root::pre.map Cell.addr++old.addr::post.map Cell.addr) := by simpa using apart
    have dis : (root::pre.map Cell.addr).Disjoint (fresh.map Cell.addr) := fun i h hf => a hf (List.mem_append_left _ h)
    have disR : (fresh.map Cell.addr).Disjoint (post.map Cell.addr) := fun i h hp => a h (List.mem_append_right _ (.tail _ hp))
    have q := (List.nodup_cons.mp nd.2.1).2
    have joined := List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd.1,packet.nodup,List.disjoint_iff_ne.mp dis⟩,q,
      fun i hi j hj e => (List.mem_append.mp hi).elim (fun h => nd.2.2 i h j (.tail _ hj) e)
        (fun h => disR h (e ▸ hj))⟩
    simpa [List.map_append,List.append_assoc] using joined
  · intro q hq
    refine res.payload src packet q ?_
    rcases List.mem_append.mp hq with h|h
    · rcases List.mem_append.mp h with h|h
      · exact Chain.hasPayload src.cells (List.mem_append_left _ h)
      · exact Chain.hasPayload packet h
    · exact Chain.hasPayload src.cells (List.mem_append_right _ (.tail _ h))

end DCH.Merger.Physical.SourceSplice
