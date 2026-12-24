module

public import DCH.Unified.Merger.GuardWindowBridge.Events
public import DCH.Unified.Merger.GuardWindowBridge.Fenced
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

open Schedule Queue
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace side p L

def buildTicketsAndRenewViewsRoutine : Routine (16+(16+16)) 10 :=
  Banks.join Schedule.build Views.both (Banks.right 16 16 8)

structure Built (a b : Views.Input) (f base : Rows 10) (pool : Finset Point)
    (t : Store (16+(16+16)) 10) (ts : List Ticket) : Prop where
  queue : Tape t.heap base pool ts
  top : t.reg (Fin.castAdd 32 6) = headQ ts
  unique : (touched ts).Nodup
  slots : ∀ q ∈ ts, q.slot ∈ f
  views : ∃ k u v, t.heap = v ∪ (u ∪ (k ∪ f)) ∧ k.Disjoint f ∧
    u.Disjoint (k ∪ f) ∧ v.Disjoint (u ∪ (k ∪ f)) ∧
    k.keys = (ts.map Ticket.addr).toFinset ∧
    Views.Built a u (t.reg (Banks.right 16 32 (Fin.castAdd 16 6))) ∧
    Views.Built b v (t.reg (Banks.right 16 32 (Banks.right 16 16 6)))

/-- The directory is read while constructing the cursors. No ticket
references the directory. The linked command cells can now be released.
The persistent contact slots carry the four geometric fence pointers. -/
theorem buildTicketsAndRenewViewsRoutine_runs {s : Mem} {xs : List Event} {es : Entries}
    {f saved base : Rows 10} {pool moved : Finset Point} {label : ℕ → Point} {damage : Damage}
    (a b : Views.Input) (legal : I.Legal) (edit : LegalReplace I side p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (dis : Disjoint I.left.toFinset I.right.toFinset)
    (dis' : Disjoint (J).left.toFinset (J).right.toFinset)
    (labels : Labels I J xs label moved damage)
    (src : Stream f base pool es xs) (sep : saved.Disjoint f) (heap : s.heap = saved ∪ f)
    (snap : Saved.Snapshot damage s.heap (s.reg 9) es)
    (keys : saved.keys = (es.map BridgeCode.Saved.row).toFinset)
    (cur : s.reg 0 = headE xs) (nil : s.reg 8 = .nil) (empty : s.reg 6 = .nil)
    (left : Seed.Contains a.base f) (right : Seed.Contains b.base f)
    (small : Views.size a b ≤ 2*L.length+52) :
    ∃ t ts, buildTicketsAndRenewViewsRoutine.Runs
        (Banks.store s.reg (Banks.store a.reg b.reg s.heap).reg s.heap) t
        (476*L.length+3790) (s.size+4*L.length+64) ∧ Built a b f base pool t ts ∧
      ts.map Ticket.slot = xs.reverse.map Event.slot ∧ ts.map unpack = xs.reverse ∧
      Events I J ts (label ∘ Ticket.slot) moved ∧ ts.length ≤ 2*L.length+12 ∧
      t.heap.keys.card = f.keys.card + ts.length + Views.size a b := by
  have ls : Saved.Listing saved (s.reg 9) es := by
    apply snap.rows.change
    intro e m
    have mem : e.row ∈ saved.keys := keys.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem m)
    rw [heap,Finmap.lookup_union_left mem]
  obtain ⟨u,k,ts,go,h,df,key,nd,top,slots,tape,record⟩ :=
    build_runs src sep heap ls keys snap.unique snap.bound.2 cur nil empty
  have out : ts.map Ticket.slot = xs.reverse.map Event.slot := by
    rw [← record,List.map_map];rfl
  have ev := labels.served out
  have count := ev.count legal edit gp gp' dis dis'
  have len : ts.length = xs.length := by simpa using congrArg List.length out
  have uniq := touched_unique df key nd slots (List.Nodup.of_map label
    (by rw [List.map_map];exact ev.distinct))
  have inc : Seed.Contains f u.heap := fun _ _ lk => by rw [h];exact under df lk
  obtain ⟨v,g,j,run,eq,x,y,one,two⟩ := Views.both_runs a b (f:=u.heap)
    (fun i r l => inc i r (left i r l)) (fun i r l => inc i r (right i r l))
  have more : Tape v.heap base pool ts := by
    apply tape.move
    intro i m
    obtain ⟨q,mq,hit⟩ := List.mem_flatMap.mp m
    have live : i ∈ u.heap := by
      rw [h,Finmap.mem_union]
      simp at hit
      rcases hit with rfl|rfl
      · exact .inl (Finmap.mem_keys.mp (key.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem mq)))
      exact .inr (slots _ mq)
    rw [eq,Finmap.lookup_union_right (fun z => y _ z (Finmap.mem_union.mpr (.inr live))),
      Finmap.lookup_union_right (fun z => x _ z live)]
  have le : u.heap.keys.card ≤ s.size+xs.length := go.output_size
  have size : v.heap.keys.card = f.keys.card+ts.length+Views.size a b := by
    rw [eq,rows_union_card y,rows_union_card x,h,rows_union_card df,key,
      List.toFinset_card_of_nodup nd,List.length_map,one.count,two.count,Views.size];omega
  rw [h] at eq x y
  refine ⟨_,ts,(Banks.runs (Banks.right 16 16 8) go run).mono (by omega) (by omega),
    ⟨more,?_,uniq,slots,k,g,j,eq,df,x,y,key,?_,?_⟩,out,record,ev,count,size⟩
  · exact (Banks.left_reg ..).trans top
  · rw [Banks.right_reg];exact one
  rw [Banks.right_reg];exact two

end DCH.Unified.Merger.GuardWindowBridge
