module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue

def bank : Fin 34 ↪ Fin R_win where
  toFun i := Fin.natAdd 124 (Fin.castLE (show 34 ≤ spare by
    unfold spare
    apply le_trans _ (MergerReplace.allowance _).property
    unfold CertRefine.Color.R SymbolicApply.MarkRegs
    omega) i)
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

theorem apart (i : Fin 124) (j : Fin 34) : win i ≠ bank j := by
  intro e
  have val : i.val = 124 + j.val := congrArg Fin.val e
  omega

def routine (b : Bool) : Routine R_win 10 :=
  .seq (win 8) (rCopy (win (head b)) (bank 0))
    (.seq (win 8) (RegisterMap.program destructor.code bank) (rClear (win (head b))))

structure Reclaimed (s t : Store R_win 10) (g k : Heap) (ys : List SiteData) (b : Bool) : Prop where
  removed : ∀ i ∈ ys.flatMap SiteData.ids, i ∈ s.heap ∧ i ∉ t.heap
  keep : ∀ i ∉ ys.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i
  localKeep : ∀ i ∉ ys.flatMap SiteData.ids, k.lookup i = g.lookup i
  count : t.size + (ys.flatMap SiteData.ids).length = s.size
  clear : t.reg (win (head b)) = .nil
  regs : ∀ i, i ≠ head b → t.reg (win i) = s.reg (win i)

variable {s v : Store R_win 10} {x : Data} {g h old f : Heap} {zs : List SiteData}
  {r : ℕ} {b : Bool}

theorem routine_runs (graph : Graph x r old) (route : Routed x v s h g zs)
    (part : Split s.heap g f) (live : ∀ z ∈ side zs b, ClosedSite x g z) :
    ∃ t k, (routine b).Runs s t (fixedCost + archiveReserve (side zs b) + 5) s.size ∧
      Split t.heap k f ∧ Reclaimed s t g k (side zs b) b := by
  have ready (z) (m : z ∈ side zs b) : z.owner = none ∧ ClosedSite x g z := by
    refine ⟨?_,live z m⟩
    obtain ⟨y,my,_,rfl⟩ := mem_side.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (route.order.subset my)
    rfl
  have nd : ((side zs b).flatMap SiteData.ids).Nodup := by
    have both := routed_unique graph route
    rw [List.flatMap_append] at both
    cases b
    · exact (List.nodup_append.mp both).1
    exact (List.nodup_append.mp both).2.1
  have small : (side zs b).length ≤ 32 := by have := route.small;cases b <;> omega
  obtain ⟨a,frag,own⟩ := queue_fragment (route.log.newRows b) nd ready
  obtain ⟨k,sp,localKeep⟩ := DisjointCoreFront.separate frag.read
  have split : Split s.heap a (k ∪ f) := by
    rw [sp.eq] at part
    exact ⟨part.eq.trans (Finmap.union_assoc ..),
      rows_disjoint_union_right.mpr ⟨sp.sep,(rows_disjoint_union_left.mp part.sep).1⟩⟩
  let u := s.put (bank 0) (s.reg (win (head b)))
  let m := RegisterMap.gather bank u
  have pos : m.reg 0 = front ((side zs b).map SiteData.addr) := by
    change u.reg (bank 0) = _
    simp [u,Store.put,route.heads]
  obtain ⟨y,go,hp⟩ := destructor.sound m (pos.symm ▸ own) split.eq split.sep
  have call := RegisterMap.runs _ bank u.reg go
  unfold m at call
  rw [RegisterMap.store_gather] at call
  let w := RegisterMap.store bank u.reg y
  let t := w.put (win (head b)) .nil
  have out : t.heap = k ∪ f := hp
  have sz : w.size ≤ s.size := call.output_size
  have keys : a.keys = ((side zs b).flatMap SiteData.ids).toFinset := by
    ext i;rw [Finmap.mem_keys,frag.mem,List.mem_toFinset]
  refine ⟨t,k,(Routine.seq_runs (win 8) (rCopy_runs s (win (head b)) (bank 0))
    (Routine.seq_runs (win 8) call (rClear_runs w (win (head b))))).mono ?_
      (max_le le_rfl (max_le le_rfl sz)),⟨out,?_⟩,?_,?_,?_,?_,by simp [t,Store.put],?_⟩
  · have := queue_cost ready small frag;omega
  · have sep := part.sep
    rw [sp.eq] at sep;exact (rows_disjoint_union_left.mp sep).2
  · intro i hit
    have mem := (frag.mem i).mpr hit
    rw [out,split.eq,Finmap.mem_union]
    exact ⟨.inl mem,split.sep i mem⟩
  · intro i off
    rw [split.eq,Finmap.lookup_union_right (mt (frag.mem i).mp off),out]
  · intro i off;exact localKeep i (by simpa [keys] using off)
  · rw [Store.size,Store.size,split.size,keys,List.toFinset_card_of_nodup nd,out,Nat.add_comm]
  intro i ne
  have eq : w.reg (win i) = u.reg (win i) :=
    RegisterMap.outside bank u.reg y.reg (fun j => (apart i j).symm)
  have diff : win i ≠ win (head b) := mt Fin.castAdd_inj.mp ne
  rw [show t.reg (win i) = w.reg (win i) from Function.update_of_ne diff ..,eq]
  exact Function.update_of_ne (apart _ _) ..

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
