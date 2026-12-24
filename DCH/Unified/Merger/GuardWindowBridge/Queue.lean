module

public import DCH.Unified.Merger.GuardWindowBridge.Issue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Schedule
open Queue

variable {s : Mem} {xs : List Event} {es : Entries} {qs : List Ticket}
    {f g saved base : Rows 10} {pool : Finset Point}

def unpack (q : Ticket) : Event := ⟨q.slot,q.old,q.query⟩

theorem loop_runs (src : Stream f base pool es xs) (sep : saved.Disjoint f)
    (ls : Saved.Listing saved (s.reg 9) es) (cap : es.length ≤ 12)
    (acc : Acc s g f saved base pool qs) (cur : s.reg 0 = headE xs) (nil : s.reg 8 = .nil) :
    ∃ t k ts, loop.Runs s t (217*xs.length+1) (s.size+xs.length) ∧
      Acc t k f saved base pool ts ∧ t.reg 9 = s.reg 9 ∧
      ts.map unpack = xs.reverse ++ qs.map unpack := by
  induction xs generalizing s g qs with
  | nil => exact ⟨s,g,qs,whileNeq_done (cur.trans nil.symm),acc,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨lk,nxt,v,tail⟩ := src
    have read : s.heap.lookup e.slot = some e.row := by
      rw [acc.heap];exact under acc.dis (under sep lk)
    have tape : Saved.Listing s.heap (s.reg 9) es := by
      rw [acc.heap]
      apply ls.change
      intro x m
      have mem : x.row ∈ saved := Finmap.mem_keys.mp
        (ls.path.mem_keys _ (List.mem_map_of_mem m))
      exact (Finmap.lookup_union_right (fun z => acc.dis _ z
        (Finmap.mem_union.mpr (.inl mem)))).trans (Finmap.lookup_union_left mem)
    obtain ⟨u,go,h,c,r,n,p⟩ := issue (e:=e) cur read tape cap nil
    let i := s.heap.keys.sup Nat.succ
    let q := e.ticket es i (s.reg 6)
    have fresh : i ∉ s.heap := fresh_notMem_heap _
    rw [acc.heap,Finmap.mem_union,not_or] at fresh
    have off : i ∉ f := fun m => fresh.2 (Finmap.mem_union.mpr (.inr m))
    have free : i ∉ g ∪ f := fun m => (Finmap.mem_union.mp m).elim fresh.1 off
    have old : (g ∪ f).lookup e.slot = some e.row :=
      under (rows_disjoint_union_right.mp acc.dis).2 lk
    have next : Acc u (g.insert i q.data) f saved base pool (q::qs) := by
      refine ⟨?_,rows_disjoint_insert_left acc.dis fresh.2,?_,?_,r,?_,?_⟩
      · change u.heap = s.heap.insert i q.data at h
        rw [h,acc.heap,rows_insert_union fresh.2]
      · rw [keys_insert_eq,acc.keys,List.map_cons,List.toFinset_cons];rfl
      · exact List.nodup_cons.mpr ⟨fun m => fresh.1 (Finmap.mem_keys.mp
          (acc.keys.symm ▸ List.mem_toFinset.mpr m)),acc.unique⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact Finmap.mem_of_lookup_eq_some lk
        exact acc.slots y m
      rw [← rows_insert_union off]
      refine ⟨?_,acc.tape.move (fun j m => Finmap.lookup_insert_of_ne _
        (fun eq => free (eq ▸ support acc m)))⟩
      rw [← acc.top]
      exact make v old (fun eq => off (eq.symm ▸ Finmap.mem_of_lookup_eq_some lk))
    obtain ⟨t,k,ts,run,result,keep,out⟩ := ih tail (p.symm ▸ ls) next (c.trans nxt) n
    have le := go.output_size
    have ne : s.reg 0 ≠ s.reg 8 := by rw [cur,nil];simp [headE,Arena.front]
    exact ⟨t,k,ts,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),result,keep.trans p,by simp [out,q,unpack,Event.ticket]⟩

def build : CertRefine.Program := .seq 8 loop (freeSpine 3 9 1 8)

theorem build_runs (src : Stream f base pool es xs) (sep : saved.Disjoint f)
    (heap : s.heap = saved ∪ f) (ls : Saved.Listing saved (s.reg 9) es)
    (keys : saved.keys = (es.map BridgeCode.Saved.row).toFinset)
    (unique : (es.map BridgeCode.Saved.row).Nodup) (cap : es.length ≤ 12)
    (cur : s.reg 0 = headE xs) (nil : s.reg 8 = .nil) (empty : s.reg 6 = .nil) :
    ∃ t k ts, build.Runs s t (217*xs.length+90) (s.size+xs.length) ∧
      t.heap = k ∪ f ∧ k.Disjoint f ∧ k.keys = (ts.map Ticket.addr).toFinset ∧
      (ts.map Ticket.addr).Nodup ∧ t.reg 6 = headQ ts ∧ (∀ q ∈ ts, q.slot ∈ f) ∧
      Tape t.heap base pool ts ∧ ts.map unpack = xs.reverse := by
  have zero : Acc s ∅ f saved base pool [] :=
    ⟨by simpa using heap,fun _ m => (Finmap.notMem_empty m).elim,by simp,by simp,empty,by simp,trivial⟩
  obtain ⟨u,k,ts,go,a,p,out⟩ := loop_runs src sep ls cap zero cur nil
  obtain ⟨ds,df⟩ := rows_disjoint_union_right.mp a.dis
  have eq : u.heap = saved ∪ (k ∪ f) := by
    rw [a.heap,← rows_union_assoc,rows_union_comm ds,rows_union_assoc]
  obtain ⟨t,run,h,_,_,keep⟩ := freeSpine_runs (s:=u) 3 9 1 8 (by decide) (by decide)
    (by decide) eq (rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ds,sep⟩) keys unique
    (by rw [p];exact ls.path)
  exact ⟨t,k,ts,(Routine.seq_runs 8 go run).mono (by rw [List.length_map];omega)
    (max_le le_rfl go.output_size),h,df,a.keys,a.unique,
    (keep 6 (by decide) (by decide) (by decide)).trans a.top,a.slots,h.symm ▸ a.tape,by simpa using out⟩

end Schedule

end DCH.Unified.Merger.GuardWindowBridge
