module
public import DCH.Unified.Merger.DisjointRetarget.Search
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointRetarget
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger DCH.Merger.Physical
open CertRefine GuardWindow GuardWindowBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Tagged
open Queue PhysMergerImpl MergerBands
variable {s : Queue.State} {base phy f : Rows 10} {pool : Finset Point} {qs : List Ticket}
    {a b : Views.Input} {u t : Store BuildWidth 10}

theorem drain_runs (ts : Tape s.heap base pool qs) (tag : ∀ x ∈ qs, Nonempty (Chains phy x.query)) (inc : Seed.Contains phy s.heap)
    (apart : ∀ i ∈ touched qs, i ∉ phy) (nd : (touched qs).Nodup)
    (ptr : s.reg cursor = headQ qs) (nil : s.reg null = .nil) :
    ∃ t rs, drain.Runs s t (cost rs) s.size ∧ t.heap = writeAll s.heap qs rs ∧
      t.heap.keys = s.heap.keys \ (qs.map Ticket.addr).toFinset ∧
      List.Forall₂ Sound qs rs ∧ Seed.Contains phy t.heap := by
  induction qs generalizing s with
  | nil =>
    exact ⟨s,[],whileNeq_done (ptr.trans nil.symm),rfl,by simp,.nil,inc⟩
  | cons x qs ih =>
    obtain ⟨a,tail⟩ := ts
    obtain ⟨t,r,go,eq,cur,keep,hit⟩ := Tagged.body_runs a (tag x List.mem_cons_self).some inc ptr
    have same (i : ℕ) (n : i ≠ x.addr) (m : i ≠ x.slot) : t.heap.lookup i = s.heap.lookup i := by
      rw [eq,commit,Finmap.lookup_erase_ne n,Finmap.lookup_insert_of_ne _ m]
    have sub : Seed.Contains phy t.heap := by
      intro i row lk
      have mem := Finmap.mem_of_lookup_eq_some lk
      exact (same i (fun e => apart i (by simp [touched,e]) mem)
        (fun e => apart i (by simp [touched,e]) mem)).trans (inc _ _ lk)
    change (x.addr :: x.slot :: touched qs).Nodup at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have live := tail.move (g:=t.heap) fun i m => same i (fun e => nd.1.2 (e ▸ m))
      (fun e => nd.2.1 (e ▸ m))
    obtain ⟨u,rs,run,out,keys,results,final⟩ := ih live (fun _ m => tag _ (.tail _ m)) sub
      (fun i m => apart i (.tail _ (.tail _ m))) nd.2.2 cur (keep.trans nil)
    have ne : s.reg cursor ≠ s.reg null := by rw [ptr,nil];simp [headQ,Arena.front]
    have le := go.output_size
    refine ⟨u,r::rs,(whileNeq_step ne go run).mono (by simp [cost];omega) (by omega),
      by rw [out,eq,writeAll],?_,.cons hit results,final⟩
    rw [keys,eq,commit,Finmap.keys_erase,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some a.slot)]
    ext i; simp;tauto


open Dispatch (first second)
structure Output (a b : Views.Input) (f base phy : Rows 10) (pool : Finset Point)
    (qs : List Ticket) (rs : List SearchResult) (t : Store ServedWidth 10) : Prop where
  hits : List.Forall₂ Sound qs rs
  written : List.Forall₂ (fun q r => Sound q r ∧ t.heap.lookup q.slot = some (contact q r) ∧
    t.heap.lookup q.addr = none) qs rs
  stored : Seed.Contains phy t.heap
  views : ∃ k g j, k.Disjoint f ∧ g.Disjoint (k ∪ f) ∧ j.Disjoint (g ∪ (k ∪ f)) ∧
    k.keys = (qs.map Ticket.addr).toFinset ∧
    Views.Built a g (t.reg (Fin.castAdd Queue.R first)) ∧
    Views.Built b j (t.reg (Fin.castAdd Queue.R second)) ∧
    t.heap = writeAll (j ∪ (g ∪ (k ∪ f))) qs rs ∧ t.heap.keys = j.keys ∪ g.keys ∪ f.keys

theorem run {phy : Rows 10} {n m : ℕ} (go : buildTicketsAndRenewViewsRoutine.Runs u t n m)
    (out : Built a b f base pool t qs) (tag : ∀ q ∈ qs, Nonempty (Chains phy q.query)) (sub : Seed.Contains phy f)
    (off : ∀ q ∈ qs, q.slot ∉ phy) :
    ∃ v rs, serve.Runs (Banks.store u.reg (fun _ => .nil) u.heap) v
      (n+3+cost rs) m ∧ Output a b f base phy pool qs rs v := by
  obtain ⟨k,g,j,heap,x,y,z,keys,l,r⟩ := out.views
  have inc : Seed.Contains phy t.heap := by
    intro i row lk
    rw [heap]
    exact under z (under y (under x (sub _ _ lk)))
  have apart : ∀ i ∈ touched qs, i ∉ phy := by
    intro i mem h
    obtain ⟨q,mq,hq⟩ := List.mem_flatMap.mp mem
    simp at hq
    rcases hq with rfl|rfl
    · obtain ⟨w,lk⟩ := Finmap.mem_iff.mp h
      exact x _ (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr
        (List.mem_map_of_mem mq))) (Finmap.mem_of_lookup_eq_some (sub _ _ lk))
    exact off q mq h
  let s := (⟨fun _ => Word.nil,t.heap⟩ : Queue.State).put cursor (t.reg (Fin.castAdd 32 6))
  obtain ⟨v,rs,drain,eq,after,hits,keep⟩ := Tagged.drain_runs (s:=s) out.queue tag inc apart out.unique
    ((Function.update_self ..).trans out.top) (Function.update_of_ne Queue.diff ..)
  have joined := Banks.feed_runs (b:=fun _ => Word.nil) (Fin.castAdd 32 6) cursor go drain
  change v.heap = writeAll t.heap qs rs at eq
  change v.heap.keys = t.heap.keys \ _ at after
  refine ⟨_,rs,joined.mono (by omega) (by change max m (max t.size t.size) ≤ m
                                          have := go.output_size
                                          omega),hits,?_,keep,k,g,j,x,y,z,keys,?_,?_,?_,?_⟩
  · change List.Forall₂ (fun q r => Sound q r ∧ v.heap.lookup q.slot = _ ∧
      v.heap.lookup q.addr = none) qs rs
    rw [eq];exact Queue.written hits out.unique
  · rw [Banks.left_reg];exact l
  · rw [Banks.left_reg];exact r
  · exact eq.trans (by rw [heap])
  change v.heap.keys = _
  rw [after,heap,← keys]
  have kg := rows_disjoint_comm (rows_disjoint_union_right.mp y).1
  have kj := rows_disjoint_comm (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp z).2).1
  ext i
  simp only [Finmap.keys_union,Finset.mem_sdiff,Finset.mem_union,Finmap.mem_keys]
  by_cases hk : i ∈ k
  · simp [hk,x i hk,kg i hk,kj i hk]
  simp [hk,or_assoc]


end Tagged

end DCH.Unified.Merger.DisjointRetarget
