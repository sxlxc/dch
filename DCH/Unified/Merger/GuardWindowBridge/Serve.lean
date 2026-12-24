module

public import DCH.Unified.Merger.GuardWindowBridge.Build
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open Queue Schedule
abbrev BuildWidth := 16+(16+16)
abbrev ServedWidth := BuildWidth+Queue.R
def serve : Routine ServedWidth 10 :=
  Banks.feed buildTicketsAndRenewViewsRoutine Queue.drain (Fin.castAdd 32 6) Queue.cursor

namespace Dispatch
variable {a b : Views.Input} {f base : Rows 10} {pool : Finset Point}
    {u t : Store BuildWidth 10} {qs : List Ticket}

def first : Fin BuildWidth := Banks.right 16 32 (Fin.castAdd 16 6)
def second : Fin BuildWidth := Banks.right 16 32 (Banks.right 16 16 6)

structure Output (a b : Views.Input) (f base : Rows 10) (pool : Finset Point)
    (qs : List Ticket) (rs : List SearchResult) (t : Store ServedWidth 10) : Prop where
  hits : List.Forall₂ Sound qs rs
  written : List.Forall₂ (fun q r => Sound q r ∧ t.heap.lookup q.slot = some (contact q r) ∧
    t.heap.lookup q.addr = none) qs rs
  stored : Seed.Contains base t.heap
  views : ∃ k g j, k.Disjoint f ∧ g.Disjoint (k ∪ f) ∧ j.Disjoint (g ∪ (k ∪ f)) ∧
    k.keys = (qs.map Ticket.addr).toFinset ∧
    Views.Built a g (t.reg (Fin.castAdd Queue.R first)) ∧
    Views.Built b j (t.reg (Fin.castAdd Queue.R second)) ∧
    t.heap = writeAll (j ∪ (g ∪ (k ∪ f))) qs rs ∧ t.heap.keys = j.keys ∪ g.keys ∪ f.keys

theorem run {n m : ℕ} (go : buildTicketsAndRenewViewsRoutine.Runs u t n m)
    (out : Built a b f base pool t qs) (sub : Seed.Contains base f)
    (off : ∀ q ∈ qs, q.slot ∉ base) :
    ∃ v rs, serve.Runs (Banks.store u.reg (fun _ => .nil) u.heap) v
      (n+3+cost rs) m ∧ Output a b f base pool qs rs v := by
  obtain ⟨k,g,j,heap,x,y,z,keys,l,r⟩ := out.views
  have inc : Seed.Contains base t.heap := by
    intro i row lk
    rw [heap]
    exact under z (under y (under x (sub _ _ lk)))
  have apart : ∀ i ∈ touched qs, i ∉ base := by
    intro i mem h
    obtain ⟨q,mq,hq⟩ := List.mem_flatMap.mp mem
    simp at hq
    rcases hq with rfl|rfl
    · obtain ⟨w,lk⟩ := Finmap.mem_iff.mp h
      exact x _ (Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr
        (List.mem_map_of_mem mq))) (Finmap.mem_of_lookup_eq_some (sub _ _ lk))
    exact off q mq h
  let s := (⟨fun _ => Word.nil,t.heap⟩ : Queue.State).put cursor (t.reg (Fin.castAdd 32 6))
  obtain ⟨v,rs,drain,eq,after,hits,keep⟩ := drain_runs (s:=s) out.queue inc apart out.unique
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

end Dispatch

end DCH.Unified.Merger.GuardWindowBridge
