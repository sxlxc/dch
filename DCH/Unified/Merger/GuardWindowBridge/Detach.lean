module

public import DCH.Unified.Merger.GuardWindowBridge.Unhook
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Removal
variable {a : Damage} {x : Site} {s : Mem} {w : Word}

theorem detach_exec (row : Stored a s.heap (s.reg 11) x w)
    (ptr : s.reg 0 = .ptr x.addr) (nil : s.reg 8 = .nil) (nd : (block x).Nodup) :
    ∃ t, detach.exec s = some t ∧ t.reg 0 = w ∧ t.reg 4 = handle ((pick a x).bind Bridge.a) ∧
      t.reg 5 = handle ((pick a x).bind Bridge.b) ∧
      (∀ i : Fin 16, i = 6 ∨ 8 ≤ i.val → t.reg i = s.reg i) ∧
      t.heap.keys = s.heap.keys \ (shells a x).toFinset ∧
      (∀ i ∉ x.addr :: shells a x, t.heap.lookup i = s.heap.lookup i) ∧
      ∀ e ∈ emitted a x, Raw t.heap e := by
  obtain ⟨r,lk,nxt,info⟩ := row
  let u := s.put 1 (r 6)
  cases eq : x.owner with
  | none =>
    rw [eq] at info
    change r 6 = .nil at info
    let t := ((u.put 4 .nil).put 5 .nil).put 0 w
    refine ⟨t,?_,by simp [t,Store.put],?_,?_,?_,?_,fun _ _ => rfl,?_⟩
    · simp +decide [detach,Step.seqList,Step.exec,ptr,lk,info,keep,nil,Store.put,t,u,nxt]
    · simp +decide [t,Store.put,handle,pick,eq]
    · simp +decide [t,Store.put,handle,pick,eq]
    · intro i hi; simp [t,u,Store.put,show i ≠ 0 by omega,show i ≠ 1 by omega,
        show i ≠ 4 by omega,show i ≠ 5 by omega]
    · simp [t,u,Store.put,shells,pick,eq]
    simp [emitted,pick,eq]
  | some b =>
    rw [eq] at info
    obtain ⟨v,own,k,l,rgt,inc,lost,one,two,raw⟩ := info
    let y := ((u.put 2 (v 0)).put 3 (v 1)).put 7 (r 7)
    have live := Finmap.mem_of_lookup_eq_some k
    have ne : x.addr ≠ b.addr := by
      intro e;exact (List.nodup_cons.mp nd).1 (by simp [eq,e])
    have select : b.edge ∈ a.bridges ↔ v 0 = s.reg 11 ∨ v 1 = s.reg 11 ∨ r 7 ≠ .nil := by
      rw [l,rgt,lost,Damage.bridges,RemoveBridges.damaged,Finset.mem_union]
      exact ⟨fun m => m.elim (fun h => (a.touch _ h).imp_right Or.inl) (fun h => .inr (.inr h)),
        fun m => m.elim (fun h => .inl (inc (.inl h))) (fun h => h.imp_left (fun z => inc (.inr z)))⟩
    by_cases hit : b.edge ∈ a.bridges
    · let g := (s.heap.erase b.addr).insert x.addr (Function.update r 6 .nil)
      let t : Mem := ⟨(((y.put 4 (handle b.a)).put 5 (handle b.b)).put 0 w).reg,g⟩
      have sel : pick a x = some b := by simp [pick,eq,hit]
      rw [shells,emitted,sel]
      refine ⟨t,?_,by simp [t,Store.put],by simp +decide [t,Store.put],
        by simp +decide [t,Store.put],?_,?_,?_,?_⟩
      · have hl := select.mp hit
        simp +decide [detach,test,Step.seqList,Step.exec,ptr,lk,own,k,Store.put,nil,y,u,t,
          retire,live,Finmap.lookup_erase_ne ne,g,one,two]
        split_ifs
        · simp +decide [ptr,nxt]
        · simp +decide [ptr,nxt]
        · rename_i q z y'
          exact (hl.elim q (fun m => m.elim z (fun n => n y'))).elim
        simp +decide [ptr,nxt]
      · intro i hi
        simp [t,y,u,Store.put,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
          show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 7 by omega]
      · change g.keys = _
        unfold g
        rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr
            (Finmap.mem_erase.mpr ⟨ne,Finmap.mem_of_lookup_eq_some lk⟩))]
        ext; simp; tauto
      · intro i m
        simp at m
        exact (Finmap.lookup_insert_of_ne _ m.1).trans (Finmap.lookup_erase_ne m.2)
      intro e m
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] at m
      obtain ⟨z,d,hz,rest⟩ := raw e m
      simp only [block,eq,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.nodup_cons,List.mem_cons,not_or] at nd
      have mem : e.row ∈ ids b.entries := List.mem_map_of_mem m
      exact ⟨z,d,(Finmap.lookup_insert_of_ne _ (show e.row ≠ x.addr from
        fun h => nd.1.2 (h ▸ mem))).trans ((Finmap.lookup_erase_ne (show e.row ≠ b.addr from fun h => nd.2.1 (h ▸ mem))).trans hz),rest⟩
    have miss := mt select.mpr hit
    simp only [not_or,not_not] at miss
    have sel : pick a x = none := by simp [pick,eq,hit]
    let t := ((y.put 4 .nil).put 5 .nil).put 0 w
    rw [shells,emitted,sel]
    refine ⟨t,?_,by simp [t,Store.put],by simp +decide [t,Store.put,handle],
      by simp +decide [t,Store.put,handle],?_,by simp [t,y,u,Store.put],fun _ _ => rfl,by simp⟩
    · simp +decide [detach,test,Step.seqList,Step.exec,ptr,lk,own,k,Store.put,nil,y,u,t,
        miss.1,miss.2.1,miss.2.2,keep,nxt]
    intro i hi
    simp [t,y,u,Store.put,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 7 by omega]

end Removal

end DCH.Unified.Merger.GuardWindowBridge
