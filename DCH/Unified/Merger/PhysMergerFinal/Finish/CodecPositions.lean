module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBlankTable
import Mathlib.Tactic

/-! Inserting the two replacement contacts into the surviving indices recovers precisely the owners of the new certificate. -/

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


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}

def seated (opt : Option Refit) (os : List OwnerRec) :=
  match opt with
  | none => os
  | some z => z.result :: os

theorem Planned.at_slot (plan : Planned x y J G v d reg k done_ opt) :
    o ∈ seated opt os ↔ o ∈ os ∨ ∃ q ∈ byContact x v d, amend opt q = o := by
  cases opt with
  | none => simp [seated,plan.2.1]
  | some z => simp [seated,plan.2.2.1,amend,or_comm,eq_comm]

def Distinct (os : List OwnerRec) :=
  ∀ o ∈ os, ∀ q ∈ os, ∀ c : Fin 4, finger o c = finger q c → o = q

theorem Distinct.sub (h : Distinct os) {ys : List OwnerRec} (sub : ys ⊆ os) : Distinct ys :=
  fun _ m _ n => h _ (sub m) _ (sub n)

include w

theorem Repaired.switch (mo : o ∈ DisjointCoreFront.owners x) :
    reowner ll rr o = if o.left = a.pivot then amend ll o else amend rr o := by
  obtain ⟨_,phase,left,right⟩ := w.prior
  have lay := phase.ready.inside.layout
  unfold reowner
  split
  · rename_i west
    obtain ⟨_,_,_,live,_⟩ := lay.physical
    obtain ⟨_,pad,cert,_⟩ := lay.logical.geometry.exists
    have east : o.right ≠ a.pivot := by
      intro e
      have lt := (owner_span live.graph cert.bare pad.legal mo).1.2.2.1
      rw [west,e] at lt
      exact lt.false
    exact right.ignore lay mo east (amend_addr ..)
  rename_i west
  rw [left.ignore lay mo west rfl]

theorem Repaired.seats :
    o ∈ seated rr (seated ll (vacancies x a.pivot)) ↔
      o ∈ DisjointCoreFront.owners (Codec.candidate x y ll rr stream) := by
  obtain ⟨_,phase,left,right⟩ := w.prior
  have lay := phase.ready.inside.layout
  rw [right.at_slot,left.at_slot,vacancy_iff,owners_candidate,List.mem_map]
  constructor
  · rintro ((⟨mo,safe⟩|⟨q,mq,e⟩)|⟨q,mq,e⟩)
    · refine ⟨o,mo,?_⟩
      exact (w.owners mo).elim (fun h => h.2.2) (fun h => (safe h.1).elim)
    · obtain ⟨m,k⟩ := Finset.mem_filter.mp mq
      have old := List.mem_toFinset.mp m
      exact ⟨q,old,(w.switch old).trans ((ite_eq_left (show q.left = a.pivot from k)).trans e)⟩
    obtain ⟨m,k⟩ := Finset.mem_filter.mp mq
    have old := List.mem_toFinset.mp m
    have off : q.left ≠ a.pivot := by
      intro eq
      obtain ⟨_,_,_,live,_⟩ := lay.physical
      obtain ⟨_,pad,cert,_⟩ := lay.logical.geometry.exists
      have lt := (owner_span live.graph cert.bare pad.legal old).1.2.2.1
      rw [eq,show q.right = a.pivot from k] at lt
      exact lt.false
    exact ⟨q,old,(w.switch old).trans ((ite_eq_right off).trans e)⟩
  rintro ⟨q,m,rfl⟩
  rw [w.switch m]
  by_cases hit : q.left = a.pivot
  · exact .inl (.inr ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,hit⟩,
      (ite_eq_left hit).symm⟩)
  rw [ite_eq_right hit]
  by_cases key : q.right = a.pivot
  · exact .inr ⟨_,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,key⟩,rfl⟩
  rw [right.ignore lay m key rfl]
  refine .inl (.inl ⟨m,?_⟩)
  intro bad
  rcases Finset.mem_union.mp bad with z|z
  · exact hit (Finset.mem_filter.mp z).2
  exact key (Finset.mem_filter.mp z).2

theorem Repaired.distinct (logic : Logical (Codec.candidate x y ll rr stream) J G u') :
    Distinct (seated rr (seated ll (vacancies x a.pivot))) := by
  intro o mo q mq col eq
  have m := (w.seats (stream:=stream)).mp mo
  have n := (w.seats (stream:=stream)).mp mq
  have src (d : Bool) (same : o.src d = q.src d) : o = q := by
    rw [owners_candidate] at m n
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp n
    have lay := w.prepared.inside.layout
    obtain ⟨_,_,_,live,_⟩ := lay.physical
    rw [reowner_sources,reowner_sources] at same
    exact congrArg _ (owner_source_unique live.graph lay.logical ma mb same)
  fin_cases col
  · exact owner_unique (d:=false) logic m n eq
  · exact owner_unique (d:=true) logic m n eq
  · exact src false eq
  exact src true eq

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
