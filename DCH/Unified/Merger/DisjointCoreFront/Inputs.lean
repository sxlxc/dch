module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open SymbolicCreate (HeapSub)

private theorem prepend {xs : List Point} (canon : xs = UpperChain xs.toFinset) :
    ∃ p, p :: xs = UpperChain (p :: xs).toFinset := by
  obtain ⟨a,ha⟩ := (xs.toFinset.finite_toSet.image Prod.fst).bddBelow
  obtain ⟨x,hx⟩ := exists_lt a
  obtain ⟨y,low⟩ := (Rim.low xs.toFinset x).exists
  refine ⟨(x,y),?_⟩
  rw [List.toFinset_cons,low.pre (Finset.Subset.refl _) (fun q m =>
    hx.trans_le (ha (Set.mem_image_of_mem _ m))),← canon]

private theorem empty_chain : ([] : List Point) = UpperChain [].toFinset := by
  apply Eq.symm
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p m
  simpa using upperVertices_subset _ (mem_upperChain.mp m)

private theorem long_chain (n : ℕ) :
    ∃ xs : List Point, xs.length = n ∧ xs = UpperChain xs.toFinset := by
  induction n with
  | zero => exact ⟨[],rfl,empty_chain⟩
  | succ n ih =>
    obtain ⟨xs,len,canon⟩ := ih
    obtain ⟨p,eq⟩ := prepend canon
    exact ⟨p::xs,by simp [len],eq⟩

theorem long_deletion (n : ℕ) :
    ∃ (I : Inputs) (p : Point), I.Legal ∧ I.right = [] ∧ I.left.length = n + 1 ∧
      LegalReplace I false p [] ∧ Tie.leader I ∅ p = false ∧ I.report (I.replace false p []) = [] := by
  obtain ⟨xs,len,canon⟩ := long_chain n
  obtain ⟨p,eq⟩ := prepend canon
  let I : Inputs := ⟨p::xs,[]⟩
  have visible : I.visible = p::xs := by
    rw [Inputs.visible,Inputs.points]
    simpa [I] using eq.symm
  have after : I.replace false p [] = ⟨xs,[]⟩ := by
    simp [Inputs.replace,Inputs.write,Inputs.side,I,splice]
  refine ⟨I,p,⟨eq,empty_chain⟩,rfl,by simp [I,len],⟨List.mem_cons_self,by rw [visible];simp,
    by rw [after];exact ⟨canon,empty_chain⟩,?_⟩,by simp [Tie.leader,I],?_⟩
  · rw [after]
    apply upperClosure_mono
    intro q m
    exact List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp m))
  have vis : (I.replace false p []).visible = xs := by
    rw [after,Inputs.visible,Inputs.points]
    simpa using canon.symm
  rw [Inputs.report,visible,vis]
  exact List.filter_eq_nil_iff.mpr (fun q m => by simp [m])

theorem directory_exists (S : Finset Point) : ∃ d h, DirStored10 d h S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => none⟩,∅,by simp [DirStored10]⟩
  | @insert p S fresh ih =>
    obtain ⟨d,h,read,inj⟩ := ih
    let i := h.keys.sup Nat.succ
    have ne (q) (m : q ∈ S) : d.base q ≠ i := by
      obtain ⟨_,lk,_⟩ := read q m
      exact fun eq => fresh_notMem_heap h (by change i ∈ h; rw [← eq]; exact Finmap.mem_of_lookup_eq_some lk)
    let e : Directory := {d with base := Function.update d.base p i}
    let r : Row := ![.scalar p.1,.scalar p.2,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]
    have fixed (q) (m : q ∈ S) : e.base q = d.base q :=
      Function.update_of_ne (show q ≠ p from fun eq => fresh (eq ▸ m)) ..
    have new : e.base p = i := Function.update_self ..
    refine ⟨e,h.insert i r,?_,?_⟩
    · intro q m
      rcases Finset.mem_insert.mp m with rfl|mq
      · rw [new];exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
      rw [fixed q mq,Finmap.lookup_insert_of_ne _ (ne q mq)]
      exact read q mq
    intro q mq v mv eq
    rcases Finset.mem_insert.mp mq with rfl|a <;> rcases Finset.mem_insert.mp mv with rfl|b
    · rfl
    · exact (ne _ b ((fixed _ b).symm.trans (eq.symm.trans new))).elim
    · exact (ne _ a ((fixed _ a).symm.trans (eq.trans new))).elim
    exact inj a b ((fixed _ a).symm.trans (eq.trans (fixed _ b)))

theorem packet_exists (d : Directory) (h : Heap) (xs : List Point) :
    ∃ g w ids, HeapSub h g ∧ Packet10 d g w xs ids ∧ ids.Nodup ∧ ∀ i ∈ ids, i ∈ g := by
  induction xs with
  | nil => exact ⟨h,.nil,[],fun _ _ => id,rfl,by simp,by simp⟩
  | cons p xs ih =>
    obtain ⟨g,w,ids,sub,pkt,nd,mem⟩ := ih
    let i := g.keys.sup Nat.succ
    let r : Row := ![.ptr (d.base p),w,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]
    have fr : i ∉ g := fresh_notMem_heap g
    have ext : HeapSub g (g.insert i r) := by
      intro j q lk
      have ne : j ≠ i := fun e => fr (e ▸ Finmap.mem_of_lookup_eq_some lk)
      exact (Finmap.lookup_insert_of_ne _ ne).trans lk
    refine ⟨_,.ptr i,i::ids,fun _ _ lk => ext _ _ (sub _ _ lk),
      ⟨rfl,r,Finmap.lookup_insert _,rfl,InitLane.packet_keep ext pkt⟩,
      List.nodup_cons.mpr ⟨fun m => fr (mem _ m),nd⟩,?_⟩
    intro j m
    exact Finmap.mem_insert.mpr ((List.mem_cons.mp m).imp_right (mem _))

end DCH.Unified.Merger.DisjointCoreFront
