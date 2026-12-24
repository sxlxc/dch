module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPermutation
import Mathlib.Tactic

/-! The combined table covers every geometric bridge exactly once. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

open DisjointCoreCreate.Bridge (Consecutive)
variable {cols : Columns}

variable {edge : Point × Point} {os : List OwnerRec} {js : List Job}

theorem label_joint (h : Label A edge a₁)
    (small : ∃ p q, Rim.Nested A.left.toFinset A.right.toFinset p q) :
    ∃ d, ∃ w : Joint A d, w.e.l = a₁ := by
  obtain ⟨d,_,_,b,ev⟩ := h.event
  obtain ⟨p,q,n⟩ := small
  have proper : DisjointCoreCreate.Bridge.Proper (A.side d).toFinset
      (A.side (!d)).toFinset edge.1 edge.2 a₁ b := by
    cases d
    · exact DisjointCoreCreate.Bridge.west n ev
    exact DisjointCoreCreate.Bridge.east n ev
  obtain ⟨_,_,_,au,vb,xa,xb,ya,yb,ord,_⟩ := proper
  obtain ⟨i,j,ik,jk,il,ir,jl,jr⟩ := DisjointCoreCreate.Bridge.equalities au vb xa xb ya yb
  exact ⟨d,⟨i,j,jk.trans ik.symm,by rw [Axis.Opens,il,ir,jl,jr];exact ord⟩,il⟩

theorem bridges (pad : TieBookWrapper.Padded J A)
    (gp : GeneralPosition A.points)
    (small : ∃ p q, Rim.Nested A.left.toFinset A.right.toFinset p q)
    (new : ∀ j ∈ js, Label A (j.l.eval τ,j.r.eval τ) (j.a.eval τ))
    (old : ∀ o ∈ os, Label A (o.edge τ) (o.leftSrc.eval τ))
    (nd : (os.map (OwnerRec.edge τ)).Nodup)
    (simple : (js.map fun j => j.a.eval τ).Nodup)
    (apart : ∀ j ∈ js, ∀ o ∈ os, j.a.eval τ ≠ o.leftSrc.eval τ)
    (covered : ∀ d, ∀ w : Joint A d, HasSource os js τ w.e.l) :
    (edgesAt τ js ++ os.map (OwnerRec.edge τ)).Perm (initialBridges A.left A.right).1 := by
  have fresh : (edgesAt τ js).Nodup := by
    apply simple.of_map.map_on
    intro j m u n eq
    have a := new j m
    rw [show (j.l.eval τ,j.r.eval τ) = (u.l.eval τ,u.r.eval τ) from eq] at a
    exact List.inj_on_of_nodup_map simple m n (a.unique (new _ n) pad.apart)
  have all : (edgesAt τ js ++ os.map (OwnerRec.edge τ)).Nodup := by
    refine List.nodup_append.mpr ⟨fresh,nd,?_⟩
    rintro e m f n rfl
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    obtain ⟨o,mo,eq⟩ := List.mem_map.mp n
    have a := old _ mo
    rw [eq] at a
    exact apart j mj o mo ((new _ mj).unique a pad.apart)
  apply (List.perm_ext_iff_of_nodup all (List.Nodup.of_map _ (bridge_contacts pad.legal false))).mpr
  intro e
  rw [List.mem_append]
  constructor
  · have mixed {a : Point} (h : Label A e a) : e ∈ (initialBridges A.left A.right).1 := by
      obtain ⟨d,l,r,_⟩ := h.event
      exact Ticket.mixed pad (by rw [Ticket.sides];exact h.edge) l r
    rintro (m|m)
    · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      exact mixed (new _ mj)
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp m
    exact mixed (old _ mo)
  intro me
  obtain ⟨a,mark⟩ := Codec.Source.initial pad gp me
  obtain ⟨d,w,rfl⟩ := label_joint mark small
  rcases covered d w with ⟨j,mj,eq⟩|⟨o,mo,eq⟩
  · exact .inl (List.mem_map.mpr ⟨j,mj,(new _ mj).determined (eq.symm ▸ mark)⟩)
  exact .inr (List.mem_map.mpr ⟨o,mo,(old _ mo).determined (eq.symm ▸ mark)⟩)

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
