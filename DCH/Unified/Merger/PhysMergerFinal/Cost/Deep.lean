module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Incident
import Mathlib.Tactic

/-! The two physical searches on a buried column are charged to actual phase decreases. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)



variable {jump : Bypasses} {patched : Heap} {reg : Fin WSlate → Word}



private theorem single_cost {w u n m : ℕ} (lim : n ≤ m + 26) :
    w * (n + 1) + u ≤ (3300 + 12*w + 12*(u+28)) * (m + 27) := by
  have l := Nat.mul_le_mul_left w (show n + 1 ≤ m + 27 by omega)
  have r := Nat.mul_le_mul_left u (show 1 ≤ m + 27 by omega)
  rw [Nat.mul_one] at r
  exact (Nat.add_le_add l r).trans (by rw [←Nat.add_mul];exact Nat.mul_le_mul_right _ (by omega))

include w
theorem Repaired.price_one (seen : Cost.Seen x y lo a.pivot hi patched)
    (saved : Saved x (temp y jump) J G a.pivot d reg k (Measured patched J.points)) :
    ∀ᶠ τ in levels, ∀ old new_ : Finset Point,
      let ds := Cost.loss (painted τ I K) (painted τ J G)
        ((DisjointCoreFront.packet false b pkt).map (TaggedPoint.eval τ)) old new_
      k ≤ queueRate * (pkt.length + ds.card + 27) := by
  rcases saved with ⟨_,_,rfl⟩|⟨o,_,one,⟨l,r,src,dst,item,ans,dev,_,hit,found,_,_,rfl,verify⟩⟩
  · exact Eventually.of_forall (fun _ _ _ => Nat.zero_le _)
  have incident : o ∈ incidentOwners x a.pivot := by
    have m : o ∈ byContact x a.pivot d := by rw [one];simp
    cases d
    · exact Finset.mem_union_left _ m
    exact Finset.mem_union_right _ m
  have own : o ∈ DisjointCoreFront.owners x :=
    owners_mem (Finset.mem_union_left (crossingOwners x lo a.pivot hi) incident)
  obtain ⟨phy,base,valid,⟨clip⟩,inc⟩ := verify
  obtain ⟨_,ok⟩ := found.sound
  obtain ⟨spec,hs,ht⟩ := hit.spec
  have mem := spec.members
  have pair := spec.pair
  rw [hs,ht] at mem pair
  have rep : Cost.Represents item (reassigned o src dst) := ⟨found.starts.1,found.starts.2,pair⟩
  have ready := w.prepared
  have lay := ready.inside.layout
  obtain ⟨_,_,_,_,_,_,post⟩ := ready.inside.slab
  have where_ : ∀ᶠ τ in levels, Start.Bridge.Located y item τ := by
    filter_upwards [found.located] with τ loc
    obtain ⟨e,l,r,ls,rs,pos,rest⟩ := loc
    exact ⟨e,l,r,ls,rs,⟨pos.left,pos.right⟩,rest⟩
  have charge := (seen.extend inc).rate lay ready.model ready.inside.call post.near
    ready.inside.pointer ready.guard.unique w.labelled valid clip where_ ok.loop rep mem
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  filter_upwards [charge,w.chargedEdge own incident hit,hit.geometry] with τ rate paid geom
  obtain ⟨_,rated⟩ := rate geom.2.1 geom.2.2 paid
  intro old new_ ds
  have cost := rated.length live.graph lay.logical old new_
  rw [DisjointCoreFront.packet,List.length_map,List.length_map] at cost
  rw [PhysMergerImpl.Phase.ticks,ok.tests]
  apply single_cost
  change ans.departures.length ≤ pkt.length + 26 + ds.card at cost
  omega

omit w in
theorem Meter.price (z : Meter x y J G lo a.pivot hi k₁ k₂)
    (r : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)
    (empty : EmptyIndex y) : MeterPrice I J K G b pkt k₁ k₂ := by
  obtain ⟨words,old,patched,jump,reg,rec_,tagged,installed,left,right⟩ := z.observed
  have ready := r.prepared
  have seen := rec_.seen ready.inside.layout ready.model ready.inside.call
    ready.guard.unique tagged empty installed.put
  filter_upwards [r.price_one seen left,r.price_one seen right] with τ west east
  intro before after_ ds
  have bound := Nat.add_le_add (west before after_) (east before after_)
  rw [←Nat.mul_add] at bound
  apply bound.trans
  rw [searchRate,Nat.mul_comm 1000,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  change pkt.length + (ds false ∪ ds true).card + 27 +
    (pkt.length + (ds false ∪ ds true).card + 27) ≤ _
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
