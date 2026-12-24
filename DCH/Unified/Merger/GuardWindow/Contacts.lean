module

public import DCH.Unified.Merger.GuardWindow.Space
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical


namespace Direction
theorem Ready.contains {a : Plan} {h pool f rest} (ready : Ready a h pool f rest) :
    Seed.Contains rest h := by
  obtain ⟨g,_,eq,sep,_⟩ := ready.localTapes.guards
  intro i r lk
  rw [ready.heap]
  apply under ready.sep
  rw [eq]
  exact under sep (under ready.apart lk)
end Direction

namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)


theorem initialFrame (hits : List.Forall₂ Queue.Sound x.batch.qs rs) :
    Seed.Contains x.pub.frame (x.batch.after rs) := by
  obtain ⟨⟨_,_,first,second,_⟩⟩ := x.views rs hits
  intro i r lk
  exact first.contains _ _ (second.contains _ _ (under x.pub.sep (under x.pub.dis lk)))

variable {t : Store (16+High) 10} {ads : List ℕ}

theorem Result.finalFrame (res : x.Result t rs ads) : Seed.Contains x.pub.frame t.heap := by
  obtain ⟨_,extra,_,_,_,_,pub⟩ := res.renewed
  obtain ⟨_,_,eq,dg,dout,_⟩ := pub.isolated
  intro i r lk
  rw [eq]
  exact under (rows_disjoint_union_left.mpr ⟨dg,dout⟩)
    ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)

open Queue

theorem Result.contacts_stored (res : x.Result t rs ads)
    (slots : ∀ q ∈ x.batch.qs, q.slot ∈ x.pub.frame) :
    List.Forall₂ (fun q r => Sound q r ∧ t.heap.lookup q.slot = some (contact q r) ∧
      (x.batch.after rs).lookup q.addr = none) x.batch.qs rs := by
  have away {i} (m : i ∈ touched x.batch.qs) : i ∉ x.batch.live := by
    intro h
    apply x.batch.away i m
    rw [← Finmap.mem_keys,x.batch.saved.keys,Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inr h)
  have support (q : Ticket) (m : q ∈ x.batch.qs) :
      q.addr ∈ touched x.batch.qs ∧ q.slot ∈ touched x.batch.qs := by
    generalize x.batch.qs = qs at m ⊢
    induction qs with
    | nil => contradiction
    | cons a qs ih =>
      rcases List.mem_cons.mp m with rfl|tail
      · simp [touched]
      exact ⟨.tail _ (.tail _ (ih tail).1),.tail _ (.tail _ (ih tail).2)⟩
  have change (q : Ticket) (m : q ∈ x.batch.qs) (r : SearchResult)
      (v : (writeAll x.batch.frame x.batch.qs rs).lookup q.slot = some (contact q r))
      (e : (writeAll x.batch.frame x.batch.qs rs).lookup q.addr = none) :
      t.heap.lookup q.slot = some (contact q r) ∧ (x.batch.after rs).lookup q.addr = none := by
    obtain ⟨mem,slot⟩ := support _ m
    obtain ⟨u,lk⟩ := Finmap.mem_iff.mp (slots _ m)
    have same := initialFrame res.contacts _ _ lk
    rw [Batch.Plan.after,Finmap.lookup_union_right (away slot),v] at same
    exact ⟨(res.finalFrame _ _ lk).trans same.symm,(Finmap.lookup_union_right (away mem)).trans e⟩
  have writes := written (h:=x.batch.frame) res.contacts x.batch.unique
  generalize writeAll x.batch.frame x.batch.qs rs = g at writes change
  generalize x.batch.after rs = h at change ⊢
  generalize x.batch.qs = qs at writes change ⊢
  clear res slots support away
  induction writes with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons ⟨a.1,change _ List.mem_cons_self _ a.2.1 a.2.2⟩
      (ih (fun q m => change q (.tail _ m)))

end Window

end DCH.Unified.Merger.GuardWindow
