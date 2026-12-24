module

public import DCH.Unified.Merger.PhysMergerImpl.Insert
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

def closeGap : Step 16 10 := .seqList [.free 0, .write 2 4 3, .write 3 3 2]

def closedHeap (h : Rows 10) (l r v : ℕ) (u w : Row) :=
  ((h.erase v).insert l (forward u (.ptr r))).insert r (backward w (.ptr l))

variable {h f : Rows 10} {l r v : ℕ} {u w : Row} {s : Mem}

theorem closeGap_runs (tag : Tag) (a : At s h f l r v u w) :
    ∃ t g, (closeGap.toRoutine 8).Runs s t 5 s.size ∧ t.reg 9 = s.reg 9 ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Joined tag h g l r v u w [] [] := by
  let t : Mem := ⟨s.reg,closedHeap s.heap l r v u w⟩
  have ml : l ∈ h := Finmap.mem_of_lookup_eq_some a.left
  have mr : r ∈ h := Finmap.mem_of_lookup_eq_some a.right
  have m : v ∈ s.heap := a.heap ▸ Finmap.mem_union.mpr (.inl a.victim)
  have left : s.heap.lookup l = some u := by rw [a.heap,Finmap.lookup_union_left ml,a.left]
  have right : s.heap.lookup r = some w := by rw [a.heap,Finmap.lookup_union_left mr,a.right]
  have ev : closeGap.exec s = some t := by
    simp +decide [closeGap,Step.seqList,Step.exec,a.ptr,a.prev,a.next,m,t,closedHeap,
      forward,backward,Finmap.lookup_erase_ne a.lv,Finmap.lookup_erase_ne a.rv,
      Finmap.lookup_insert_of_ne _ a.lr.symm,left,right]
  refine ⟨t,closedHeap h l r v u w,(Step.sound _ 8 ev).1,rfl,?_,?_,
    ⟨by simp,by simp,rfl,?_,?_,Finmap.lookup_insert _,trivial,?_⟩⟩
  · change closedHeap s.heap _ _ _ _ _ = _
    rw [closedHeap,a.heap,rows_erase_union (a.sep _ a.victim),Finmap.insert_union,Finmap.insert_union]
    rfl
  · exact rows_disjoint_insert_left (rows_disjoint_insert_left
      (fun _ x => a.sep _ (Finmap.mem_erase.mp x).2) (a.sep _ ml)) (a.sep _ mr)
  · rw [closedHeap,keys_insert_eq,keys_insert_eq,Finmap.keys_erase,
      Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨a.lv,Finmap.mem_keys.mpr ml⟩),
      Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨a.rv,Finmap.mem_keys.mpr mr⟩)]
    simp
  · rw [closedHeap,Finmap.lookup_insert_of_ne _ a.lr,Finmap.lookup_insert]
    rfl
  intro i _ il ir iv
  rw [closedHeap,Finmap.lookup_insert_of_ne _ ir,Finmap.lookup_insert_of_ne _ il,
    Finmap.lookup_erase_ne iv]

def fill (tag : Tag) : CertRefine.Program :=
  repeatWhileNeq 1 8 8 ((insertCell tag).toRoutine 8)

def joinGap (tag : Tag) : CertRefine.Program :=
  .seq 8 (fill tag) (closeGap.toRoutine 8)

/-- Inserting a whole packet takes one allocation per cell, even with
shared packet and directory rows. Release happens after the final allocation. -/
theorem joinGap_runs (tag : Tag) (a : At s h f l r v u w)
    {d : Directory} {xs : List Point} {ads : List ℕ}
    (base : ∀ x ∈ xs, ∃ row, f.lookup (d.base x) = some row ∧
      row 0 = .scalar x.1 ∧ row 1 = .scalar x.2)
    (packet : Packet10 d f (s.reg 1) xs ads) :
    ∃ t g bs, (joinGap tag).Runs s t (25*xs.length+7) (s.size+xs.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ Joined tag h g l r v u w xs bs := by
  suffices ∃ y t g bs, (fill tag).Runs s y (25*xs.length+1) (s.size+xs.length) ∧
      (closeGap.toRoutine 8).Runs y t 5 y.size ∧ t.reg 9 = s.reg 9 ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ Joined tag h g l r v u w xs bs by
    obtain ⟨y,t,g,bs,go,run,post⟩ := this
    exact ⟨t,g,bs,(Routine.seq_runs 8 go run).mono le_rfl (max_le le_rfl go.output_size),post⟩
  induction xs generalizing s h ads l u with
  | nil =>
    cases ads with
    | cons => contradiction
    | nil =>
      obtain ⟨t,g,go,post⟩ := closeGap_runs tag a
      have null : s.reg 1 = .nil := packet
      exact ⟨s,t,g,[],whileNeq_done (null.trans a.zero.symm),go,post⟩
  | cons x xs ih =>
    obtain ⟨b,j,tail,step,fresh,ne,keep,ready,pkt⟩ :=
      insertCell_runs tag a (base _ List.mem_cons_self) packet
    obtain ⟨y,t,g,bs,go,run,root,heap,sep,z⟩ :=
      ih ready (fun q m => base q (.tail _ m)) pkt
    have sz := step.output_size
    refine ⟨y,t,g,j::bs,(whileNeq_step ne step go).mono ?_ ?_,run,root.trans keep,
      heap,sep,Joined.cons (Finmap.mem_of_lookup_eq_some a.left) fresh a.victim a.lr a.lv z⟩
    all_goals rw [List.length_cons]; omega

end Link

end DCH.Unified.Merger.PhysMergerImpl
