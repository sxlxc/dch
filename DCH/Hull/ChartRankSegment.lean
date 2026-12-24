module

public import DCH.Hull.ChartRankPush
import Mathlib.Tactic

/-! Connect the update to the reset loop. After changing the selected
slot and one header, the old links still delimit the consumed segment. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {a : ℕ} {b : List (Route h)} {r : Route h} {ys pre : List ℕ}
  {z : Rows 6}

structure Segment (addr : Route h → ℕ) (m : Rows 6) (pre ys : List ℕ)
    (a : ℕ) (ids : List ℕ) (b : List (Route h)) (bs : Buckets (Route h)) (r : Route h) : Prop where
  leading : Prefix m (front ys .nil) pre
  stop : ∀i∈pre,Word.ptr i≠front ys .nil
  top : HeaderAt addr m a b (front ids .nil)
  rest : Table addr m ids bs
  nd : (pre++a::ids).Nodup
  live : addr r∈m
  sep : addr r∉pre++a::ids
  other : addr r∉b.map addr
  chain : Slot.Chain addr m b

theorem Segment.edited (ok : Segment addr m pre ys a ids b bs r)
    (link : Slot.Patch m k (.ptr (addr r))) (head : Rewrite k z [a])
    (at_ : HeaderAt addr z a (r::b) (front ids .nil)) :
    Prefix z (front ys .nil) pre ∧ Table addr z (a::ids) ((r::b)::bs) := by
  obtain ⟨_,suf,diff⟩ := List.nodup_append.mp ok.nd
  have same (i) (hi : i∈pre++a::ids) (ne : i≠a) : z.lookup i=m.lookup i := by
    have avoid : addr r≠i := fun eq => ok.sep (eq.symm ▸ hi)
    exact (head.outside i (mt List.mem_singleton.mp ne)).trans (link.outside i (by simp [avoid]))
  refine ⟨ok.leading.move ?_,.cons at_ (ok.rest.move ?_)⟩
  · intro i hi
    exact same i (List.mem_append_left _ hi) (diff i hi a (.head _))
  · intro i hi
    exact same i (List.mem_append_right _ (.tail _ hi))
      (fun eq => (List.nodup_cons.mp suf).1 (eq ▸ hi))

def publish : Code := .seq 9 push reset

theorem publish_runs (s : Mem) (heap : s.heap=m ∪ frame)
    (reg : Registers s ys (.ptr (addr r))) (ptr : s.reg 7=.ptr a)
    (current : s.reg 11=front pre (front ys .nil))
    (ok : Segment addr m pre ys a ids b bs r) :
    ∃t k z,publish.Runs s t (17*pre.length+35) s.size ∧ t.heap=z ∪ frame ∧
      Slot.Patch m k (.ptr (addr r)) ∧ Slot.Chain addr k (r::b) ∧ Rewrite k z (a::pre) ∧
      Table addr z (pre.reverse++a::ids) (List.replicate pre.length []++(r::b)::bs) ∧
      t.reg 7=front (pre.reverse++a::ids) .nil ∧ t.reg 5=s.reg 5 ∧ t.reg 6=s.reg 6 := by
  have sep : a≠addr r := fun eq => ok.sep
    (List.mem_append_right _ (List.mem_cons.mpr (.inl eq.symm)))
  obtain ⟨u,k,q,go_,eq,patch,link,change,top,c,held,hd,cur⟩ :=
    push_runs s heap reg ptr ok.top ok.live sep ok.other ok.chain
  obtain ⟨before,after⟩ := ok.edited patch change top
  have pending : Pending u pre (front ys .nil) (front (a::ids) .nil) :=
    ⟨c.flag,c.zero,held,c.blank,c.end_,cur.trans current,ok.stop⟩
  obtain ⟨t,z,run,union,same,tab,head,slot,chain⟩ := reset_runs u eq pending before after ok.nd
  have full := Routine.seq_runs 9 go_ run
  exact ⟨t,k,z,full.mono (by omega) (max_le le_rfl go_.output_size),union,patch,link,
    change.trans same,tab,head,slot.trans (c.slot.trans reg.slot.symm),chain.trans hd⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
