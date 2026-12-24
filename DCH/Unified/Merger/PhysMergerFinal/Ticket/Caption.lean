module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.SelectOuter
import Mathlib.Tactic

/-! Old search-node names and both spine links are kept in a fixed bank until installation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open SpineFront SpineCore ArchivePath Extract
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {args : Fin 64 → Word} {tab : IncidentTable}

def caption (j : Fin 6) (i : Fin 4) : Fin 64 := Fin.natAdd 32 (Cost.slot j i)

structure Caption (w : Work root I J K G u b flip p xs h f src out)
    (a : Fin 64 → Word) (j : Fin 6) (o : OwnerRec) : Prop where
  left : a (caption j 0) = .ptr o.leftSrc.addr
  right : a (caption j 1) = .ptr o.rightSrc.addr
  owner : ∃ row, h.lookup o.addr = some row ∧ a (caption j 2) = row 6 ∧ a (caption j 3) = row 7

structure Captured (w : Work root I J K G u b flip p xs h f src out)
    (v : Fin 64 → Word) : Prop where
  recorded : Recorded (v ∘ Fin.castAdd 32) w.x w.lo w.a.pivot w.hi
  captions : ∀ j, v (Fin.castAdd 32 (Cost.slot j 3)) = .nil ∨
    ∃ o ∈ DisjointCoreFront.owners w.x, Encodes (v ∘ Fin.castAdd 32) j o ∧ Caption w v j o

theorem Captured.covers (log : Captured w args) (hd : Incident w east o) :
    ∃ j, Eligible (args ∘ Fin.castAdd 32) east j := by
  obtain ⟨j,m⟩ := log.recorded.covers _ hd.damaged
  exact ⟨j,(eligibility log.recorded _ _).mpr ⟨o,hd,m⟩⟩

theorem Captured.eligible (log : Captured w args) (hd : Eligible (args ∘ Fin.castAdd 32) east j) :
    ∃ o, Incident w east o ∧ Encodes (args ∘ Fin.castAdd 32) j o ∧ Caption w args j o := by
  obtain ⟨p,old,code⟩ := (eligibility log.recorded _ _).mp hd
  rcases log.captions j with empty|⟨y,m,enc,cap⟩
  · exact (hd.1 (empty.trans log.recorded.nodes.zero.symm)).elim
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have uniq : (w.x.all.map Loc.node).Nodup := nd.2.1.1.2.1
  have eq := List.inj_on_of_nodup_map uniq (Placement.ownerEnds live.graph _ old.mem).1
    (Placement.ownerEnds live.graph _ m).1 (Word.ptr.inj (code.1.symm.trans enc.1))
  cases owner_unique (d:=false) post.logical old.mem m eq
  exact ⟨_,old,code,cap⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
