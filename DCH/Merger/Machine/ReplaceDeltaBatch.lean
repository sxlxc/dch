module

public import DCH.Merger.Machine.ReplaceDeltaAcquire
import Mathlib.Tactic

/-! Run the public requests in stream order. Each iteration also emits the id for the marker register and the event queue. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

variable {p : Proposal} {q : Point} {side : Bool} {o : Option ℕ} {pick : MarkerReader}


open ReversePatch.Spine
variable {qs : List Point} {oldId : Point→Option ℕ} {edges : Point→Proposal} {items : Point→ℕ} {work : ℕ}

inductive Collect (pick : MarkerReader) (side : Bool) :
    Mem → List Shells → Mem → List Answer → List ℕ → ℕ → Prop where
  | done (s : Mem) : Collect pick side s [] s [] [] 1
  | more {s t u z a w zs as' is' k} (head : Request pick side s z t a w)
      (tail : Collect pick side t zs u as' is' k) :
      Collect pick side s (z::zs) u (a::as') (a.1::is') (w+3+k)

def bornIds (oldId : Point→Option ℕ) (items : Point→ℕ) (qs : List Point) :=
  ((qs.filter fun q => (oldId q).isNone).map items).reverse

structure Batch (pick : MarkerReader) (side : Bool) (s : Mem) (qs : List Point)
    (edges : Point→Proposal) (oldId : Point→Option ℕ) (t : Mem) (items : Point→ℕ)
    (work : ℕ) : Prop where
  run : Collect pick side s (qs.map (fun q => shells (edges q))) t
    (dataRows items (fun q => CrossingFields.ofProposal side (edges q)) qs) (qs.map items) work
  bill : work≤(measureCost+442)*qs.length+1
  alloc : Allocated s.heap t.heap (bornIds oldId items qs)
  data : ∀q∈qs,Issued t.heap q (edges q) (oldId q) (items q)

theorem Batch.issued (pass : Batch pick side s qs edges oldId t items work)
    (m : q∈qs) (new : oldId q=none) : items q∉s.heap.keys :=
  separate_nodes pass.alloc _ (List.mem_reverse.mpr (List.mem_map.mpr
    ⟨q,List.mem_filter.mpr ⟨m,by simp [new]⟩,rfl⟩))

theorem Batch.size (pass : Batch pick side s qs edges oldId t items work) :
    t.size=s.size+(qs.filter fun q => (oldId q).isNone).length := by
  have card := pass.alloc.size
  rw [bornIds,List.length_reverse,List.length_map] at card
  exact card

theorem collect (s : Mem) (side : Bool) (distinct : qs.Nodup)
    (input : ∀q∈qs,Pending s.heap pick q (edges q) (oldId q)) :
    ∃t items work,Batch pick side s qs edges oldId t items work := by
  induction qs generalizing s with
  | nil => exact ⟨s,fun _ => 0,1,.done s,by simp,.nil,fun _ m => by cases m⟩
  | cons q qs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp distinct
    obtain ⟨u,i,a,step,cost,al,good⟩ := request s side (input q List.mem_cons_self)
    obtain ⟨t,items,k,result⟩ := ih u nd (fun x m => (input x (.tail _ m)).lift al)
    let out := Function.update items q i
    have self : out q=i := Function.update_self ..
    have kept : ∀x∈qs,out x=items x :=
      fun x m => Function.update_of_ne (show x≠q from fun h => away (h ▸ m)) _ _
    refine ⟨t,out,a+3+k,?_,?_,?_,?_⟩
    · have eq : dataRows out (fun x => CrossingFields.ofProposal side (edges x)) qs=
          dataRows items (fun x => CrossingFields.ofProposal side (edges x)) qs :=
        List.map_congr_left (fun x m => by simp only [kept x m])
      change Collect _ _ _ _ _ ((out q,_)::dataRows out _ qs) _ _
      rw [List.map_cons,List.map_cons,self,eq,List.map_congr_left kept]
      exact .more step result.run
    · have h := result.bill
      rw [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · have eq : bornIds oldId out (q::qs)=bornIds oldId items qs++issue (oldId q) i := by
        have rest : (qs.filter fun x => (oldId x).isNone).map out=
            (qs.filter fun x => (oldId x).isNone).map items :=
          List.map_congr_left (fun x m => kept x (List.mem_filter.mp m).1)
        cases h : oldId q <;> simp [bornIds,h,self,rest,issue]
      rw [eq]
      exact append_allocations al result.alloc
    · intro x m
      rcases List.mem_cons.mp m with rfl|hx
      · rw [self];exact good.lift result.alloc
      · rw [kept x hx];exact result.data x hx

end Difference

end DCH.Merger.Physical.PaperReplace
